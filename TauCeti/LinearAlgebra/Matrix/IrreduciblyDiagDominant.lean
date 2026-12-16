/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.LinearAlgebra.Matrix.Communication
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Irreducible diagonal dominance

A matrix is irreducibly diagonally dominant by rows if its matrix of entry norms is
irreducible, every row is weakly diagonally dominant, and some row is strictly dominant.
Taussky's theorem says that such a matrix is nonsingular, over any normed field.

The strict row need not be a row where a kernel vector attains its maximum norm:
irreducibility propagates that maximum along the nonzero entries to every row.
This criterion applies when strict diagonal dominance holds only at a boundary row.

If moreover the matrix is real, with nonnegative diagonal and nonpositive off-diagonal entries,
then it is a nonsingular M-matrix and all entries of its inverse are positive. This follows from a
minimum principle over any linearly ordered ring: for a matrix with nonpositive off-diagonal entries
and nonnegative row sums whose off-diagonal entries connect all indices, a vector `x` with `A x`
entrywise nonnegative and not zero is entrywise positive.

## Main results

* `Matrix.det_ne_zero_of_isIrreduciblyDiagDominant`: Taussky's theorem.
* `Matrix.pos_of_mulVec_nonneg_of_mulVec_ne_zero`: the minimum principle.
* `Matrix.inv_apply_pos_of_isIrreducibleGenerator_neg`: if such a matrix is invertible, then every
  entry of its inverse is positive.
* `Matrix.isUnit_and_inv_pos_of_isIrreduciblyDiagDominant`: an irreducibly diagonally dominant
  real matrix with nonnegative diagonal and nonpositive off-diagonal entries is invertible, and
  every entry of its inverse is positive.

## References

* W. Auzinger and J. M. Melenk, *Iterative Solution of Large Linear Systems*,
  lecture notes, TU Wien (2023), Definition 5.4 and Theorem 5.4.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM (2003),
  Corollary 4.8 (the transposed, column-dominant version).
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed.,
  Applied Mathematical Sciences 95, Springer (2016), Theorem C.48(b), p. 447, and Corollary C.52,
  p. 449, for the positive inverse.
-/

public section

open Finset

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- Row diagonal dominance with an irreducible matrix of norms and at least one strict row. -/
structure IsIrreduciblyDiagDominant (A : Matrix n n K) : Prop where
  irreducible : IsIrreducible (A.map norm)
  row_le (i : n) : ∑ j ∈ univ.erase i, ‖A i j‖ ≤ ‖A i i‖
  exists_lt : ∃ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖

variable {A : Matrix n n K}

-- In a maximal row of a kernel vector, both inequalities in the dominance estimate saturate.
private lemma IsIrreduciblyDiagDominant.row_sum_eq
    (hA : A.IsIrreduciblyDiagDominant) {x : n → K} (hx : A *ᵥ x = 0) {i : n}
    (hi : ∀ j, ‖x j‖ ≤ ‖x i‖) :
    (∑ j ∈ univ.erase i, ‖A i j‖ * ‖x j‖) = ‖A i i‖ * ‖x i‖ := by
  have hlow : ‖A i i‖ * ‖x i‖ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * ‖x j‖ := by
    simpa only [zero_sub, norm_neg] using
      (Matrix.norm_sub_diag_mul_le_of_mulVec_eq_smul (μ := (0 : K)) (by simpa using hx) i)
  refine le_antisymm ?_ hlow
  calc
    _ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * ‖x i‖ :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)
    _ = (∑ j ∈ univ.erase i, ‖A i j‖) * ‖x i‖ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA.row_le i) (norm_nonneg _)

-- Equality in a maximal row forces every nonzero entry to lead to another maximal coordinate.
private lemma IsIrreduciblyDiagDominant.norm_eq_of_entry_ne_zero
    (hA : A.IsIrreduciblyDiagDominant) {x : n → K} (hx : A *ᵥ x = 0) {i j : n}
    (hi : ∀ k, ‖x k‖ ≤ ‖x i‖) (hij : A i j ≠ 0) : ‖x j‖ = ‖x i‖ := by
  by_cases hji : j = i
  · simp [hji]
  have hle (k : n) (_ : k ∈ univ.erase i) :
      ‖A i k‖ * ‖x k‖ ≤ ‖A i k‖ * ‖x i‖ :=
    mul_le_mul_of_nonneg_left (hi k) (norm_nonneg _)
  have heq : (∑ k ∈ univ.erase i, ‖A i k‖ * ‖x k‖) =
      ∑ k ∈ univ.erase i, ‖A i k‖ * ‖x i‖ := by
    apply le_antisymm (sum_le_sum hle)
    rw [hA.row_sum_eq hx hi, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hA.row_le i) (norm_nonneg _)
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr hij)
    ((sum_eq_sum_iff_of_le hle).mp heq j (mem_erase.mpr ⟨hji, mem_univ j⟩)))

/-- **Taussky's theorem.** An irreducibly diagonally dominant matrix over a normed field has
nonzero determinant. Weak dominance in all rows and strict dominance in just one row suffice. -/
theorem det_ne_zero_of_isIrreduciblyDiagDominant (hA : A.IsIrreduciblyDiagDominant) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := A.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨s, hs⟩ := hA.exists_lt
  have : Nonempty n := ⟨s⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ‖x i‖)
  have hmax (j : n) : ‖x j‖ ≤ ‖x i‖ := hi ▸ le_sup' (fun i ↦ ‖x i‖) (mem_univ j)
  have hpos : 0 < ‖x i‖ := by
    by_contra! h
    apply hx0
    ext j
    exact norm_eq_zero.mp (le_antisymm ((hmax j).trans h) (norm_nonneg _))
  let : Quiver n := toQuiver (A.map norm)
  have hall (j : n) : ‖x j‖ = ‖x i‖ := by
    obtain ⟨p, hp⟩ := hA.irreducible.connected i j
    clear hp
    induction p with
    | nil => rfl
    | @cons j k _ e ih =>
      have hj (l : n) : ‖x l‖ ≤ ‖x j‖ := by rw [ih]; exact hmax l
      exact (hA.norm_eq_of_entry_ne_zero hx hj (norm_pos_iff.mp e.down)).trans ih
  have hrow := hA.row_sum_eq hx (fun j ↦ by rw [hall j, hall s])
  simp_rw [hall] at hrow
  rw [← sum_mul] at hrow
  exact (ne_of_lt (mul_lt_mul_of_pos_right hs hpos)) hrow

/-! ### The minimum principle and the positivity of the inverse -/

section Positive

variable {R : Type*} [LinearOrder R]

omit [DecidableEq n] in
/-- **Minimum principle.** Let `A` have nonpositive off-diagonal entries and nonnegative row sums,
and suppose that any two indices are joined by a chain of nonzero off-diagonal entries. If `A x` is
entrywise nonnegative and not zero, then `x` is entrywise positive. -/
theorem pos_of_mulVec_nonneg_of_mulVec_ne_zero [Ring R] [IsStrictOrderedRing R]
    {A : Matrix n n R} (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hrow : ∀ i, 0 ≤ ∑ j, A i j)
    (hirr : (-A).IsIrreducibleGenerator) {x : n → R} (hx : ∀ i, 0 ≤ (A *ᵥ x) i)
    (hx0 : A *ᵥ x ≠ 0) (i : n) : 0 < x i := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_min x
  refine lt_of_lt_of_le ?_ (hm i)
  by_contra! hxm
  -- In a row where `x` attains its minimum `x m ≤ 0`, all the terms below are nonpositive.
  have hsplit (a : n) :
      (A *ᵥ x) a = ∑ k, A a k * (x k - x m) + (∑ k, A a k) * x m := by
    simp only [mulVec, dotProduct, sum_mul, ← sum_add_distrib, mul_sub, sub_add_cancel]
  have hterm (a : n) (ha : x a = x m) (k : n) : A a k * (x k - x m) ≤ 0 := by
    rcases eq_or_ne a k with rfl | hak
    · simp [ha]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff a k hak) (sub_nonneg.2 (hm k))
  have hle (a : n) : (∑ k, A a k) * x m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hrow a) hxm
  -- Hence they vanish, and the minimum spreads along the nonzero entries to every index.
  have hsum (a : n) (ha : x a = x m) : ∑ k, A a k * (x k - x m) = 0 :=
    (sum_nonpos fun k _ ↦ hterm a ha k).antisymm <|
      (hsplit a ▸ hx a).trans (add_le_of_nonpos_right (hle a))
  have hall (a : n) : x a = x m := by
    refine (isIrreducibleGenerator_iff.1 hirr m a).mem_of_mem (s := {a | x a = x m})
      (fun b hb k _ hbk ↦ ?_) rfl
    have h0 := (sum_eq_zero_iff_of_nonpos fun k _ ↦ hterm b hb k).1 (hsum b hb) k (mem_univ k)
    have hne : A b k ≠ 0 := by simpa using hbk.ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hne)
  refine hx0 (funext fun a ↦ (hx a).antisymm' ?_)
  rw [hsplit a, hsum a (hall a), zero_add]
  exact hle a

/-- An invertible matrix with nonpositive off-diagonal entries and nonnegative row sums, in which
any two indices are joined by a chain of nonzero off-diagonal entries, has an entrywise positive
inverse. -/
theorem inv_apply_pos_of_isIrreducibleGenerator_neg [CommRing R] [IsStrictOrderedRing R]
    {A : Matrix n n R} (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hrow : ∀ i, 0 ≤ ∑ j, A i j)
    (hirr : (-A).IsIrreducibleGenerator) (hA : IsUnit A) (i j : n) : 0 < A⁻¹ i j := by
  have hcol : A *ᵥ (A⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]
  have h := pos_of_mulVec_nonneg_of_mulVec_ne_zero hoff hrow hirr
    (x := A⁻¹ *ᵥ Pi.single j 1) (fun k ↦ ?_) ?_ i
  · simpa using h
  · rw [hcol]
    have h1 : (0 : n → R) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
    exact h1 k
  · rw [hcol]
    simp

/-- An irreducibly diagonally dominant real matrix with nonnegative diagonal and nonpositive
off-diagonal entries is a nonsingular M-matrix with an entrywise positive inverse: it is
invertible, and every entry of its inverse is positive. -/
theorem isUnit_and_inv_pos_of_isIrreduciblyDiagDominant {A : Matrix n n ℝ}
    (hdiag : ∀ i, 0 ≤ A i i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hA : A.IsIrreduciblyDiagDominant) : IsUnit A ∧ ∀ i j, 0 < A⁻¹ i j := by
  have hAu : IsUnit A := (isUnit_iff_isUnit_det A).2
    (det_ne_zero_of_isIrreduciblyDiagDominant hA).isUnit
  refine ⟨hAu, inv_apply_pos_of_isIrreducibleGenerator_neg hoff (fun i ↦ ?_)
    (isIrreducibleGenerator_iff.2 fun i j ↦ ?_) hAu⟩
  · have hsum : ∑ j ∈ univ.erase i, ‖A i j‖ = -∑ j ∈ univ.erase i, A i j := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj ↦ Real.norm_of_nonpos (hoff i j (ne_of_mem_erase hj).symm)
    have h := hA.row_le i
    rw [hsum, Real.norm_of_nonneg (hdiag i)] at h
    rw [← add_sum_erase _ _ (mem_univ i)]
    linarith
  · have h := ((isIrreducible_iff_forall_transGen hA.irreducible.nonneg).1 hA.irreducible i j)
    refine (leadsTo_iff_reflTransGen_pos.2 h.to_reflTransGen).mono fun a b hab hpos ↦ ?_
    rw [map_apply, norm_pos_iff] at hpos
    rw [Matrix.neg_apply, neg_pos]
    exact (hoff a b hab).lt_of_ne hpos

end Positive

end Matrix
