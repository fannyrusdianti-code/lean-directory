import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty h
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) },
          Nat.sqrt (a0 * a1)) := by
      simp [addLiq, h, hr0, hr1]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m },
          m) := by
      simp [addLiq, h, hm]
    rw [hadd]
    have key : ∀ a r : Nat, m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro a r hmle
      calc m * r ≤ (a * p.shares / r) * r :=
            Nat.mul_le_mul hmle (Nat.le_refl r)
        _ ≤ a * p.shares := Nat.div_mul_le_self _ _
    have key0 : m * p.r0 ≤ a0 * p.shares :=
      key a0 p.r0 (hm ▸ Nat.min_le_left _ _)
    have key1 : m * p.r1 ≤ a1 * p.shares :=
      key a1 p.r1 (hm ▸ Nat.min_le_right _ _)
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
      have e2 : (p.shares + m) * a0 = p.shares * a0 + m * a0 :=
        Nat.add_mul _ _ _
      rw [e1, e2]
      have hc : a0 * p.shares = p.shares * a0 := Nat.mul_comm _ _
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
      have e2 : (p.shares + m) * a1 = p.shares * a1 + m * a1 :=
        Nat.add_mul _ _ _
      rw [e1, e2]
      have hc : a1 * p.shares = p.shares * a1 := Nat.mul_comm _ _
      omega
