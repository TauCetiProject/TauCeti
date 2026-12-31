/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Algebra of finite averages

Over a ring in which the number of terms is invertible, the average `⅟#s • ∑ i ∈ s, f i` of a
family is the usual normalised sum. Averaging a constant family returns the constant. This is the
step that closes averaging arguments (Reynolds operators, Bochner averages, Maschke-type
projections) once the averaged terms have been shown to coincide.

The mean of a nonempty finite family in an ordered `ℚ≥0`-module with finite joins is at most its
supremum.

Over any ring in which `#s` is invertible, the squared deviation from an average expands into the
double sum of centered products. This identity is useful for second-moment calculations without any
independence assumptions.

## Main results

* `Finset.invOf_card_smul_sum_const`: `⅟#s • ∑ _i ∈ s, v = v`.
* `Fintype.invOf_card_smul_sum_const`: the same over all of a finite type.
* `Fintype.inv_card_smul_sum_const`: the division-semiring form when `(#ι : R) ≠ 0`.
* `Finset.eq_inv_card_smul_sum_iff`: a point is the average of a finite family if and only if the
  deviations from it sum to zero.
* `Finset.expect_le_sup'`: the mean over a nonempty finset is at most its `Finset.sup'`.
* `Fintype.expect_le_ciSup`: the mean of a nonempty finite family is at most its supremum.
* `Finset.invOf_card_mul_sum_sub_sq`: the squared deviation as a double sum over any ring in which
  `#s` is invertible.
* `Finset.inv_card_mul_sum_sub_sq`: the division-ring form when `(#s : R) ≠ 0`.
-/

public section

open scoped BigOperators

section Invertible

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Averaging a constant over a finset returns it. -/
theorem Finset.invOf_card_smul_sum_const (s : Finset ι) [Invertible (s.card : R)] (v : M) :
    ⅟(s.card : R) • ∑ _i ∈ s, v = v := by
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]

/-- Averaging a constant over a finite type returns it. -/
theorem Fintype.invOf_card_smul_sum_const [Fintype ι] [h : Invertible (Fintype.card ι : R)]
    (v : M) : ⅟(Fintype.card ι : R) • ∑ _i : ι, v = v := by
  let : Invertible ((Finset.univ : Finset ι).card : R) :=
    h.copy _ (congrArg Nat.cast Finset.card_univ)
  exact Finset.invOf_card_smul_sum_const (R := R) Finset.univ v

/-- Averaging a constant over a finite type in a module over a division semiring where `#ι ≠ 0`
returns it. -/
theorem Fintype.inv_card_smul_sum_const {ι R M : Type*} [Fintype ι] [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (hι : (Fintype.card ι : R) ≠ 0) (v : M) :
    (Fintype.card ι : R)⁻¹ • ∑ _i : ι, v = v := by
  have : Invertible (Fintype.card ι : R) := invertibleOfNonzero hι
  simpa only [invOf_eq_inv] using Fintype.invOf_card_smul_sum_const (R := R) v

end Invertible

/-- A point is the average of a finite family if and only if the deviations from it sum to zero,
over a division ring in which `(#s : R) ≠ 0`. -/
theorem Finset.eq_inv_card_smul_sum_iff {ι R M : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] {s : Finset ι} (hs : (s.card : R) ≠ 0) {x : M} {f : ι → M} :
    x = (s.card : R)⁻¹ • ∑ i ∈ s, f i ↔ ∑ i ∈ s, (f i - x) = 0 := by
  rw [eq_inv_smul_iff₀ hs, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul,
    sub_eq_zero, eq_comm]

section Expect

/-- The mean over a nonempty finset in an ordered `ℚ≥0`-module with finite joins is at most its
supremum. -/
theorem Finset.expect_le_sup' {ι α : Type*} [SemilatticeSup α] [AddCommMonoid α]
    [IsOrderedAddMonoid α] [Module ℚ≥0 α] [PosSMulMono ℚ≥0 α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    𝔼 i ∈ s, f i ≤ s.sup' hs f :=
  Finset.expect_le hs fun _ hi ↦ Finset.le_sup' f hi

/-- The mean of a nonempty finite family in an ordered `ℚ≥0`-module with a conditionally complete
lattice structure is at most its supremum. -/
theorem Fintype.expect_le_ciSup {ι α : Type*} [Fintype ι] [Nonempty ι]
    [ConditionallyCompleteLattice α] [AddCommMonoid α] [IsOrderedAddMonoid α]
    [Module ℚ≥0 α] [PosSMulMono ℚ≥0 α] (f : ι → α) :
    𝔼 i, f i ≤ ⨆ i, f i := by
  simpa only [Finset.sup'_univ_eq_ciSup] using
    Finset.expect_le_sup' Finset.univ Finset.univ_nonempty f

end Expect

/-- **The squared deviation of an average, as a double sum.** Over any ring in which `#s` is
invertible, the square of `⅟(#s) * ∑ i ∈ s, a i - b` is `⅟(#s) ^ 2` times the double sum of
`(a i - b) * (a j - b)` over `s × s`. -/
theorem Finset.invOf_card_mul_sum_sub_sq {ι R : Type*} [Ring R] (s : Finset ι)
    [Invertible (s.card : R)] (a : ι → R) (b : R) :
    (⅟(s.card : R) * (∑ i ∈ s, a i) - b) ^ 2 =
      ⅟(s.card : R) ^ 2 * ∑ i ∈ s, ∑ j ∈ s, (a i - b) * (a j - b) := by
  have hconst : ⅟(s.card : R) * ∑ _i ∈ s, b = b := by
    simpa only [smul_eq_mul] using s.invOf_card_smul_sum_const (R := R) b
  have h1 : ⅟(s.card : R) * (∑ i ∈ s, a i) - b = ⅟(s.card : R) * ∑ i ∈ s, (a i - b) := by
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
  rw [h1, (Nat.cast_commute _ _).invOf_left.mul_pow, sq (∑ i ∈ s, (a i - b)), Finset.sum_mul_sum]

/-- **The squared deviation of an average, as a double sum.** Over a division ring in which
`(#s : R) ≠ 0`, the square of `(#s)⁻¹ * ∑ i ∈ s, a i - b` is `(#s)⁻¹ ^ 2` times the double sum of
`(a i - b) * (a j - b)` over `s × s`. -/
theorem Finset.inv_card_mul_sum_sub_sq {ι R : Type*} [DivisionRing R] (s : Finset ι)
    (hs : (s.card : R) ≠ 0) (a : ι → R) (b : R) :
    ((s.card : R)⁻¹ * (∑ i ∈ s, a i) - b) ^ 2 =
      (s.card : R)⁻¹ ^ 2 * ∑ i ∈ s, ∑ j ∈ s, (a i - b) * (a j - b) := by
  have : Invertible (s.card : R) := invertibleOfNonzero hs
  simpa only [invOf_eq_inv] using s.invOf_card_mul_sum_sub_sq a b
