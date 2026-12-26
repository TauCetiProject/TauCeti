/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic

/-!
# Bounds on adjoint root profiles

A coefficientwise upper bound on all roots also bounds their absolute values, since roots
occur in opposite pairs. It therefore gives an explicit support bound for the adjoint profile
of any integral diagram, including diagrams with negative labels. For labels in `0, 1, 2`,
twice the sum of the coefficient bounds suffices. The inequalities on graded multiplicities
can consequently be checked in a finite interval.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- The profile vanishes outside the bound obtained by weighting root coefficient bounds
with the absolute values of the labels. -/
theorem adjointRootProfile_eq_zero_of_bound_lt_abs {b : Fin t.rank → ℤ}
    (hb : ∀ k i, t.simpleRootCoefficients ht k i ≤ b i)
    (a : Fin t.rank → ℤ) {m : ℤ} (hm : (∑ i, |a i| * b i) < |m|) :
    t.adjointRootProfile ht a m = 0 := by
  classical
  have hb0 (i) : 0 ≤ b i := by
    exact (abs_nonneg _).trans (t.abs_simpleRootCoefficients_le ht hb (t.simpleIndex ht i) i)
  have hm0 : m ≠ 0 := by
    intro h
    simp only [h, abs_zero] at hm
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hb0 i))) hm
  rw [adjointRootProfile_apply, ite_eq_right hm0, zero_add, Finset.card_filter_eq_zero_iff]
  intro k _ hk
  exact (not_le_of_gt hm) (hk ▸ t.abs_sum_simpleRootCoefficients_mul_le ht hb a k)

/-- For labels `0, 1, 2`, twice the sum of coefficient bounds is a uniform support bound. -/
theorem adjointRootProfile_eq_zero_of_two_mul_sum_lt_abs {b : Fin t.rank → ℤ}
    (hb : ∀ k i, t.simpleRootCoefficients ht k i ≤ b i)
    (a : Fin t.rank → Fin 3) {m : ℤ} (hm : 2 * ∑ i, b i < |m|) :
    t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) m = 0 := by
  apply t.adjointRootProfile_eq_zero_of_bound_lt_abs ht hb
  refine lt_of_le_of_lt ?_ hm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb0 := (abs_nonneg _).trans (t.abs_simpleRootCoefficients_le ht hb (t.simpleIndex ht i) i)
  have ha : |(a i : ℤ)| ≤ 2 := by
    rw [Int.abs_natCast]
    exact_mod_cast (a i).is_le
  exact mul_le_mul_of_nonneg_right ha hb0

/-- Beyond a support bound, the nonnegative-degree multiplicity inequalities are automatic.
Thus it suffices to test them on a finite type, from zero through the bound, inclusive. -/
theorem forall_adjointRootProfile_add_two_le_iff (a : Fin t.rank → ℤ) {B : ℕ}
    (hB : ∀ m : ℤ, (B : ℤ) < |m| → t.adjointRootProfile ht a m = 0) :
    (∀ m : ℤ, 0 ≤ m → t.adjointRootProfile ht a (m + 2) ≤ t.adjointRootProfile ht a m) ↔
      ∀ m : Fin (B + 1),
        t.adjointRootProfile ht a ((m : ℤ) + 2) ≤ t.adjointRootProfile ht a (m : ℤ) := by
  refine ⟨fun h m ↦ h m (by positivity), fun h m hm ↦ ?_⟩
  by_cases hmB : m ≤ (B : ℤ)
  · simpa only [Int.toNat_of_nonneg hm] using h ⟨m.toNat, by omega⟩
  · rw [hB (m + 2) (by rw [abs_of_nonneg (by omega)]; omega)]
    exact Nat.zero_le _

/-- Beyond a common support bound, two profiles agree, and profiles are symmetric. Thus agreement
above a degree `i` needs testing only in the finitely many degrees from zero through the bound. -/
theorem forall_lt_adjointRootProfile_eq_iff (a a' : Fin t.rank → ℤ) (i : ℤ) {B : ℕ}
    (hB : ∀ m : ℤ, (B : ℤ) < |m| → t.adjointRootProfile ht a m = 0)
    (hB' : ∀ m : ℤ, (B : ℤ) < |m| → t.adjointRootProfile ht a' m = 0) :
    (∀ m : ℤ, i < m → t.adjointRootProfile ht a m = t.adjointRootProfile ht a' m) ↔
      ∀ m : Fin (B + 1), i < (m : ℤ) →
        t.adjointRootProfile ht a (m : ℤ) = t.adjointRootProfile ht a' (m : ℤ) := by
  refine ⟨fun h m ↦ h m, fun h m hm ↦ ?_⟩
  by_cases hmB : |m| ≤ (B : ℤ)
  · rw [Int.abs_eq_natAbs] at hmB
    have h' := h ⟨m.natAbs, by omega⟩ (by simpa using hm.trans_le (le_abs_self m))
    rcases Int.natAbs_eq m with h0 | h0 <;> rw [h0] <;> simpa using h'
  · rw [hB m (not_le.mp hmB), hB' m (not_le.mp hmB)]

end TauCeti.DynkinType
