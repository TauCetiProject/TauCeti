/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.MMatrix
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

The diagonal entries of such a matrix `A` are nonzero. Given `r > 0`, the property passes to any
matrix whose diagonal entries are at least `r` times, and whose off-diagonal entries at most `r`
times, those of `A` in norm, with the same off-diagonal zero pattern. This is how it is used for
the matrices `λ D + L + U` and `λ (D + L) + U` with `‖λ‖ ≥ 1`, taking `r = ‖λ‖`, that govern the
eigenvalues of the Jacobi and Gauss–Seidel matrices.

If moreover the matrix is real, with nonnegative diagonal and nonpositive off-diagonal entries,
then it is a nonsingular M-matrix and all entries of its inverse are positive. This follows from a
minimum principle over any linearly ordered ring: for a matrix with nonpositive off-diagonal entries
and nonnegative row sums whose off-diagonal entries connect all indices, a vector `x` with `A x`
entrywise nonnegative and not zero is entrywise positive.

## Main results

* `Matrix.det_ne_zero_of_isIrreduciblyDiagDominant`: Taussky's theorem.
* `Matrix.IsIrreduciblyDiagDominant.diag_ne_zero`: the diagonal entries are nonzero.
* `Matrix.IsIrreduciblyDiagDominant.of_norm_le`: irreducible diagonal dominance passes to a
  matrix with a diagonal at least `r` times larger and off-diagonal entries at most `r` times
  larger, with the same off-diagonal zero pattern.
* `Matrix.norm_apply_self_eq_sum_norm_add_sum`: in a real row with nonnegative diagonal and
  nonpositive off-diagonal entries, the diagonal entry is the sum of the off-diagonal norms plus
  the row sum.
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

/-- The diagonal entries of an irreducibly diagonally dominant matrix are nonzero: a zero
diagonal entry would make its whole row zero, which irreducibility forbids. -/
theorem IsIrreduciblyDiagDominant.diag_ne_zero (hA : A.IsIrreduciblyDiagDominant) (i : n) :
    A i i ≠ 0 := by
  -- A nonempty chain of nonzero entries leaves `i`; its first step is an entry `A i k ≠ 0`.
  obtain ⟨k, hk, -⟩ := Relation.TransGen.head'_iff.mp
    ((isIrreducible_iff_forall_transGen hA.irreducible.nonneg).mp hA.irreducible i i)
  rw [map_apply] at hk
  rcases eq_or_ne k i with rfl | hki
  · exact norm_pos_iff.mp hk
  · exact norm_pos_iff.mp (hk.trans_le ((single_le_sum (fun j _ ↦ norm_nonneg (A i j))
      (mem_erase.mpr ⟨hki, mem_univ k⟩)).trans (hA.row_le i)))

/-- Irreducible diagonal dominance passes from `A` to a matrix `B` whose diagonal entries are at
least `r` times those of `A` in norm and whose off-diagonal entries are at most `r` times those of
`A` in norm and vanish only where those of `A` do, for some `r > 0`. -/
theorem IsIrreduciblyDiagDominant.of_norm_le {B : Matrix n n K}
    (hA : A.IsIrreduciblyDiagDominant) {r : ℝ} (hr : 0 < r)
    (hdiag : ∀ i, r * ‖A i i‖ ≤ ‖B i i‖) (hoff : ∀ i j, i ≠ j → ‖B i j‖ ≤ r * ‖A i j‖)
    (hne : ∀ i j, i ≠ j → A i j ≠ 0 → B i j ≠ 0) : B.IsIrreduciblyDiagDominant := by
  have hsum (i : n) : ∑ j ∈ univ.erase i, ‖B i j‖ ≤ r * ∑ j ∈ univ.erase i, ‖A i j‖ := by
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ hoff i j (ne_of_mem_erase hj).symm
  refine ⟨hA.irreducible.mono (fun i j ↦ norm_nonneg (B i j)) fun i j hij ↦ ?_,
    fun i ↦ (hsum i).trans ((mul_le_mul_of_nonneg_left (hA.row_le i) hr.le).trans (hdiag i)), ?_⟩
  · rw [map_apply, norm_pos_iff] at hij ⊢
    rcases eq_or_ne i j with rfl | hij'
    · exact norm_pos_iff.mp ((mul_pos hr (norm_pos_iff.mpr hij)).trans_le (hdiag i))
    · exact hne i j hij' hij
  · obtain ⟨i, hi⟩ := hA.exists_lt
    exact ⟨i, (hsum i).trans_lt ((mul_lt_mul_of_pos_left hi hr).trans_le (hdiag i))⟩

/-- In a row of a real matrix with nonnegative diagonal entry and nonpositive off-diagonal entries,
the diagonal entry is the sum of the norms of the off-diagonal entries plus the row sum. -/
theorem norm_apply_self_eq_sum_norm_add_sum {A : Matrix n n ℝ} {i : n} (hdiag : 0 ≤ A i i)
    (hoff : ∀ j, j ≠ i → A i j ≤ 0) :
    ‖A i i‖ = ∑ j ∈ univ.erase i, ‖A i j‖ + ∑ j, A i j := by
  have hsum : ∑ j ∈ univ.erase i, ‖A i j‖ = -∑ j ∈ univ.erase i, A i j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj ↦ Real.norm_of_nonpos (hoff j (ne_of_mem_erase hj))
  rw [hsum, ← add_sum_erase _ _ (mem_univ i), Real.norm_of_nonneg hdiag]
  ring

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
  · have h := hA.row_le i
    rw [norm_apply_self_eq_sum_norm_add_sum (hdiag i) fun j hj ↦ hoff i j hj.symm] at h
    linarith
  · have h := ((isIrreducible_iff_forall_transGen hA.irreducible.nonneg).1 hA.irreducible i j)
    refine (leadsTo_iff_reflTransGen_pos.2 h.to_reflTransGen).mono fun a b hab hpos ↦ ?_
    rw [map_apply, norm_pos_iff] at hpos
    rw [Matrix.neg_apply, neg_pos]
    exact (hoff a b hab).lt_of_ne hpos

end Matrix
