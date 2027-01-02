/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Order.GroupWithZero.CovBy
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

/-!
# Positivity of the minors of order at most two

All entries and all `2 × 2` minors of a matrix are positive as soon as its entries and its
`2 × 2` minors on adjacent rows and adjacent columns are positive. This is the case `k = 2` of
Fekete's criterion `Matrix.forall_minor_pos_iff_forall_solidMinor_pos`, in terms of the entries.
Since only adjacent indices matter, it holds for rows and columns indexed by any locally finite
orders, for instance by `ℕ` or `ℤ`.

For a matrix of order three, this tests the nine entries and four minors. It does not test the
determinant: an example shows a singular matrix of order three that satisfies the criterion.

## Main results

* `Matrix.forall_minor_le_two_pos_iff_forall_covBy`: the criterion for rows and columns in locally
  finite orders, where adjacent means that one index covers the other.
* `Matrix.forall_minor_le_two_pos_iff_forall_castSucc_succ`: the criterion for rows and columns
  indexed by `Fin (p + 1)` and `Fin (q + 1)`.

## References

* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. **54**
  (2022), Theorem 2.3.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every minor of order at most two of a matrix with rows and columns in locally finite orders is
positive if and only if its entries are positive and so is every `2 × 2` minor on two rows and two
columns that are adjacent, in the sense that the second covers the first. -/
theorem forall_minor_le_two_pos_iff_forall_covBy {ι κ : Type*} [Preorder ι] [LocallyFiniteOrder ι]
    [Preorder κ] [LocallyFiniteOrder κ] (A : Matrix ι κ R) :
    (∀ ⦃m : ℕ⦄, m ≤ 2 → ∀ ⦃rows : Fin m → ι⦄ ⦃cols : Fin m → κ⦄, StrictMono rows →
      StrictMono cols → 0 < (A.submatrix rows cols).det) ↔
    (∀ i j, 0 < A i j) ∧
      ∀ ⦃i i'⦄, i ⋖ i' → ∀ ⦃j j'⦄, j ⋖ j' → A i j' * A i' j < A i j * A i' j' := by
  constructor
  · refine fun h ↦ ⟨fun i j ↦ ?_, fun i i' hi j j' hj ↦ ?_⟩
    · simpa only [det_fin_one, submatrix_apply, cons_val_zero] using
        h one_le_two (strictMono_vecEmpty (a := i)) (strictMono_vecEmpty (a := j))
    · simpa only [det_fin_two, submatrix_apply, cons_val_zero, cons_val_one, sub_pos] using
        h le_rfl (strictMono_vecEmpty.vecCons hi.lt) (strictMono_vecEmpty.vecCons hj.lt)
  · rintro ⟨hpos, hadj⟩ m hm rows cols hrows hcols
    interval_cases m
    · simp
    · simpa using hpos _ _
    · simpa [det_fin_two] using (TauCeti.forall_mul_lt_mul_iff_forall_covBy₂
        fun i j ↦ (hpos i j).le).2 hadj (hrows zero_lt_one) (hcols zero_lt_one)

/-- Every minor of order at most two of a `(p + 1) × (q + 1)` matrix is positive if and only if its
entries are positive and so are its `p q` minors of order two on consecutive rows and consecutive
columns. -/
theorem forall_minor_le_two_pos_iff_forall_castSucc_succ {p q : ℕ}
    (A : Matrix (Fin (p + 1)) (Fin (q + 1)) R) :
    (∀ ⦃m : ℕ⦄, m ≤ 2 → ∀ ⦃rows : Fin m → Fin (p + 1)⦄ ⦃cols : Fin m → Fin (q + 1)⦄,
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det) ↔
    (∀ i j, 0 < A i j) ∧ ∀ (i : Fin p) (j : Fin q),
      A i.castSucc j.succ * A i.succ j.castSucc < A i.castSucc j.castSucc * A i.succ j.succ := by
  rw [forall_minor_le_two_pos_iff_forall_covBy]
  refine and_congr_right fun _ ↦
    ⟨fun h i j ↦ h i.castSucc_covBy_succ j.castSucc_covBy_succ, fun h i i' hi j j' hj ↦ ?_⟩
  have hcov {n : ℕ} {a b : Fin (n + 1)} (hab : a ⋖ b) :
      ∃ k : Fin n, a = k.castSucc ∧ b = k.succ := by
    have := Fin.val_add_one_eq_of_covBy hab
    exact ⟨⟨a, by omega⟩, rfl, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl, rfl⟩ := hcov hi
  obtain ⟨j, rfl, rfl⟩ := hcov hj
  exact h i j

/-- The minors of order at most two of this matrix are positive, but the matrix is singular, so it
is not totally positive. -/
example : letI A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 2, 3; 1, 3, 5]
    (∀ ⦃m : ℕ⦄, m ≤ 2 → ∀ ⦃rows cols : Fin m → Fin 3⦄, StrictMono rows → StrictMono cols →
      0 < (A.submatrix rows cols).det) ∧ ¬A.IsTotallyPos := by
  refine ⟨(forall_minor_le_two_pos_iff_forall_castSucc_succ _).2
    (by simp [Fin.forall_fin_succ]), fun h ↦ ?_⟩
  simpa [det_fin_three] using h.det_pos

end Matrix
