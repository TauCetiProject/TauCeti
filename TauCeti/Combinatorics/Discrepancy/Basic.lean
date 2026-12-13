/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# The discrepancy of a real matrix

A colouring of a finite set `V` is a map `x : V → ℤˣ`, read as a vector of signs `±1`; zero is
not a colour. The discrepancy of a real matrix `A` with rows indexed by `ι` and columns by `V` is
the least, over all colourings `x`, of the largest absolute row sum `|∑ j, A i j * x j|`, that is
of the sup-norm of `A x`. For the `0/1` incidence matrix of a family of sets it measures how evenly
a two-colouring of the points can split every set of the family.

Since there are finitely many colourings the infimum is attained, and the discrepancy is at most
`c ≥ 0` exactly when some colouring keeps every row sum within `[-c, c]`. With no rows the largest
row sum is `0`, so the discrepancy of a matrix without rows (or without columns) is `0`.

## Main definitions

* `Matrix.discrepancy A`: the discrepancy of a real matrix `A`.

## Main results

* `Matrix.discrepancy_nonneg`, `Matrix.discrepancy_le`: the discrepancy is nonnegative and at most
  the largest row sum of any colouring.
* `Matrix.exists_eq_discrepancy`: some colouring attains the discrepancy.
* `Matrix.discrepancy_le_iff`, `Matrix.le_discrepancy_iff`: upper and lower bounds in terms of
  colourings and row sums.
* `Matrix.discrepancy_submatrix_le`: keeping only some of the rows (possibly with repetitions)
  does not increase the discrepancy.
* `Matrix.discrepancy_submatrix_equiv`: reindexing the rows and the columns along equivalences
  does not change the discrepancy.
* `Matrix.discrepancy_of_isEmpty_left`, `Matrix.discrepancy_of_isEmpty_right`: a matrix with no
  rows or no columns has discrepancy `0`.
* `Matrix.discrepancy_of_unique`: a `1 × 1` matrix `[a]` has discrepancy `|a|`.
* `Matrix.exists_not_bddAbove_abs_sum_mul_sub`: if some column of `A` is unbounded, then for
  every `w` some colouring `x` has unbounded row errors `|∑ k, A i k * (x k - w k)|`.

## References

* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), §1.1.
-/

public section

namespace Matrix

variable {ι κ V : Type*} [Fintype V]

/-- The discrepancy of a real matrix `A` (rows indexed by `ι`, columns by `V`): the least, over
colourings `x : V → ℤˣ`, of the largest absolute row sum `|∑ j, A i j * x j|`. With no rows the
largest row sum is `0`. -/
noncomputable def discrepancy (A : Matrix ι V ℝ) : ℝ :=
  ⨅ x : V → ℤˣ, ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)|

/-- Unfolding the discrepancy: the infimum over colourings of the largest absolute row sum. -/
theorem discrepancy_def (A : Matrix ι V ℝ) :
    A.discrepancy = ⨅ x : V → ℤˣ, ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| := (rfl)

/-- The largest absolute row sum of a colouring is nonnegative. -/
private theorem iSup_abs_sum_nonneg (A : Matrix ι V ℝ) (x : V → ℤˣ) :
    0 ≤ ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The discrepancy is nonnegative. -/
theorem discrepancy_nonneg (A : Matrix ι V ℝ) : 0 ≤ A.discrepancy :=
  Real.iInf_nonneg fun x ↦ iSup_abs_sum_nonneg A x

/-- The discrepancy is at most the largest absolute row sum of any colouring. -/
theorem discrepancy_le (A : Matrix ι V ℝ) (x : V → ℤˣ) :
    A.discrepancy ≤ ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| :=
  Finite.ciInf_le (fun x : V → ℤˣ ↦ ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)|) x

/-- The discrepancy is attained: some colouring has largest absolute row sum equal to it. -/
theorem exists_eq_discrepancy (A : Matrix ι V ℝ) :
    ∃ x : V → ℤˣ, ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| = A.discrepancy :=
  Finite.ciInf_mem _

/-- For `c ≥ 0`, the discrepancy is at most `c` exactly when some colouring keeps every absolute
row sum at most `c`. -/
theorem discrepancy_le_iff [Finite ι] (A : Matrix ι V ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.discrepancy ≤ c ↔ ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| ≤ c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := A.exists_eq_discrepancy
    exact ⟨x, fun i ↦
      (Finite.le_ciSup (fun i ↦ |∑ j, A i j * ((x j : ℤ) : ℝ)|) i).trans (hx.trans_le h)⟩
  · rintro ⟨x, hx⟩
    exact (A.discrepancy_le x).trans (Real.iSup_le hx hc)

/-- For a matrix with at least one row, the discrepancy is at least `c` exactly when every
colouring has some row whose absolute sum is at least `c`. -/
theorem le_discrepancy_iff [Finite ι] [Nonempty ι] (A : Matrix ι V ℝ) {c : ℝ} :
    c ≤ A.discrepancy ↔ ∀ x : V → ℤˣ, ∃ i, c ≤ |∑ j, A i j * ((x j : ℤ) : ℝ)| := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := Finite.ciSup_mem fun i ↦ |∑ j, A i j * ((x j : ℤ) : ℝ)|
    exact ⟨i, (h.trans (A.discrepancy_le x)).trans_eq hi.symm⟩
  · intro h
    refine le_ciInf fun x ↦ ?_
    obtain ⟨i, hi⟩ := h x
    exact hi.trans (Finite.le_ciSup (fun i ↦ |∑ j, A i j * ((x j : ℤ) : ℝ)|) i)

/-- Keeping only some of the rows of a matrix, possibly reordered or repeated, does not increase
its discrepancy. -/
theorem discrepancy_submatrix_le [Finite ι] (A : Matrix ι V ℝ) (f : κ → ι) :
    (A.submatrix f id).discrepancy ≤ A.discrepancy := by
  obtain ⟨x, hx⟩ := A.exists_eq_discrepancy
  refine ((A.submatrix f id).discrepancy_le x).trans ?_
  rw [← hx]
  exact Real.iSup_le (fun k ↦ Finite.le_ciSup (fun i ↦ |∑ j, A i j * ((x j : ℤ) : ℝ)|) (f k))
    (iSup_abs_sum_nonneg A x)

/-- Reindexing the rows and the columns along equivalences does not increase the discrepancy. -/
private theorem discrepancy_submatrix_equiv_le {W : Type*} [Fintype W] (A : Matrix ι V ℝ)
    (r : κ ≃ ι) (e : W ≃ V) : (A.submatrix r e).discrepancy ≤ A.discrepancy := by
  obtain ⟨x, hx⟩ := A.exists_eq_discrepancy
  refine ((A.submatrix r e).discrepancy_le (x ∘ e)).trans_eq ?_
  rw [← hx, ← r.iSup_comp]
  refine iSup_congr fun k ↦ congrArg abs ?_
  simpa only [submatrix_apply, Function.comp_apply] using
    e.sum_comp fun v ↦ A (r k) v * ((x v : ℤ) : ℝ)

/-- Reindexing the rows and the columns of a matrix along equivalences does not change its
discrepancy. -/
@[simp]
theorem discrepancy_submatrix_equiv {W : Type*} [Fintype W] (A : Matrix ι V ℝ) (r : κ ≃ ι)
    (e : W ≃ V) : (A.submatrix r e).discrepancy = A.discrepancy := by
  refine le_antisymm (A.discrepancy_submatrix_equiv_le r e) ?_
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    using (A.submatrix r e).discrepancy_submatrix_equiv_le r.symm e.symm

/-- A matrix with no rows has discrepancy `0`. -/
@[simp]
theorem discrepancy_of_isEmpty_left [IsEmpty ι] (A : Matrix ι V ℝ) : A.discrepancy = 0 :=
  le_antisymm ((A.discrepancy_le_iff le_rfl).2 ⟨fun _ ↦ 1, isEmptyElim⟩) A.discrepancy_nonneg

/-- A matrix with no columns has discrepancy `0`: every row sum is empty. -/
@[simp]
theorem discrepancy_of_isEmpty_right [IsEmpty V] (A : Matrix ι V ℝ) : A.discrepancy = 0 := by
  refine le_antisymm ((A.discrepancy_le isEmptyElim).trans ?_) A.discrepancy_nonneg
  simp

/-- A `1 × 1` matrix `[a]` has discrepancy `|a|`: both colours give the row sum `±a`. -/
@[simp]
theorem discrepancy_of_unique [Unique ι] [Unique V] (A : Matrix ι V ℝ) :
    A.discrepancy = |A default default| := by
  have h (x : V → ℤˣ) : ⨆ i, |∑ j, A i j * ((x j : ℤ) : ℝ)| = |A default default| := by
    simp [abs_mul, abs_unit_intCast]
  obtain ⟨x, hx⟩ := A.exists_eq_discrepancy
  rw [← hx, h]

/-- If some column of `A` is unbounded in absolute value, then for every `w : V → ℝ` some
colouring `x` has unbounded row errors `|∑ k, A i k * (x k - w k)|`. -/
theorem exists_not_bddAbove_abs_sum_mul_sub (A : Matrix ι V ℝ) (w : V → ℝ)
    {j : V} (hj : ¬BddAbove (Set.range fun i ↦ |A i j|)) :
    ∃ x : V → ℤˣ, ¬BddAbove (Set.range fun i ↦ |∑ k, A i k * (((x k : ℤ) : ℝ) - w k)|) := by
  classical
  by_contra! h
  obtain ⟨B₁, hB₁⟩ := h 1
  obtain ⟨B₂, hB₂⟩ := h (Function.update (1 : V → ℤˣ) j (-1))
  refine hj ⟨(B₁ + B₂) / 2, Set.forall_mem_range.2 fun i ↦ ?_⟩
  -- two colourings that differ only at `j` have row sums that differ by `2 * A i j`
  have hdiff : ∑ k, A i k * ((((1 : V → ℤˣ) k : ℤ) : ℝ) - w k) -
      ∑ k, A i k * ((((Function.update (1 : V → ℤˣ) j (-1) k : ℤˣ) : ℤ) : ℝ) - w k) =
        2 * A i j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [Function.update_self, Pi.one_apply, Units.val_one, Units.val_neg]
      push_cast
      ring
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  have h₁ := hB₁ ⟨i, rfl⟩
  have h₂ := hB₂ ⟨i, rfl⟩
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Matrix
