/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Prescribed matrix marginals

`Matrix.HasMarginals` records the row and column sums used in matrix scaling and transportation.
`Matrix.transportPolytope` consists of the nonnegative matrices with those sums.
The two families of sums have the same total (`Matrix.HasMarginals.sum_eq`).
These sums bound the entries of a nonnegative matrix and determine its cost whenever each
entry's unit cost splits into a row price and a column price.

Transposing a matrix exchanges its marginals (`Matrix.hasMarginals_transpose`), and relabelling the
rows and columns relabels them (`Matrix.hasMarginals_submatrix_equiv`). The matrix of a bijection
has unit marginals (`Equiv.hasMarginals_toMatrix_toPEquiv`).
-/

public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ]

/-- `P` has row sums `a` and column sums `b`, that is `(∑ j, P i j) = a i` and
`(∑ i, P i j) = b j` for all `i` and `j`.

This is the two sum equalities only. The nonnegativity of a matrix with these marginals is a
separate hypothesis, as it is in the results below. -/
def HasMarginals [AddCommMonoid R] (P : Matrix ι κ R) (a : ι → R) (b : κ → R) : Prop :=
  (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j)

@[simp] theorem hasMarginals_def [AddCommMonoid R] (P : Matrix ι κ R) (a : ι → R) (b : κ → R) :
    HasMarginals P a b ↔ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) := Iff.rfl

/-- The row sums and the column sums of a matrix have the same total. -/
theorem HasMarginals.sum_eq [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) : ∑ i, a i = ∑ j, b j := by
  simp only [← hP.1, ← hP.2]
  exact Finset.sum_comm

/-- If all row and column sums of a matrix are nonzero, then every row and every column has a
nonzero entry. -/
theorem HasMarginals.biTotal_ne_zero [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    Relator.BiTotal fun i j ↦ P i j ≠ 0 :=
  ⟨fun i ↦ by simpa using Finset.exists_ne_zero_of_sum_ne_zero ((hP.1 i).trans_ne (ha i)),
    fun j ↦ by simpa using Finset.exists_ne_zero_of_sum_ne_zero ((hP.2 j).trans_ne (hb j))⟩

/-- Transposing a matrix exchanges its row and column sums. -/
theorem hasMarginals_transpose [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    Pᵀ.HasMarginals b a ↔ P.HasMarginals a b := by
  simp [and_comm]

/-- Relabelling the rows and the columns of a matrix relabels its row and column sums. -/
theorem hasMarginals_submatrix_equiv [AddCommMonoid R] {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e : ι' ≃ ι) (f : κ' ≃ κ) {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    (P.submatrix e f).HasMarginals (a ∘ e) (b ∘ f) ↔ P.HasMarginals a b := by
  simp only [hasMarginals_def, submatrix_apply, Function.comp_apply]
  exact and_congr (e.forall_congr fun i => by rw [Equiv.sum_comp f (P (e i))])
    (f.forall_congr fun j => by rw [Equiv.sum_comp e (P · (f j))])

/-- The matrix of a bijection has unit marginals. -/
@[simp↓]
theorem _root_.Equiv.hasMarginals_toMatrix_toPEquiv [DecidableEq κ] [AddCommMonoid R] [One R]
    (σ : ι ≃ κ) : (σ.toPEquiv.toMatrix : Matrix ι κ R).HasMarginals 1 1 := by
  refine (hasMarginals_def _ _ _).2 ⟨by simp, fun j ↦ ?_⟩
  rw [← σ.symm.sum_comp]
  simp

/-- The transport polytope of `a` and `b` consists of the nonnegative matrices with row sums
`a` and column sums `b`. For real probability marginals, `TauCeti.RealPlans μ ν` describes
the same set with plans written as functions on `ι × κ`. -/
def transportPolytope [AddCommMonoid R] [LE R] (a : ι → R) (b : κ → R) : Set (Matrix ι κ R) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b}

@[simp] theorem mem_transportPolytope [AddCommMonoid R] [LE R]
    {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    P ∈ transportPolytope a b ↔ (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b :=
  Iff.rfl

/-- Every entry of a nonnegative matrix is at most its row sum and its column sum. -/
theorem HasMarginals.apply_le [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) (h0 : ∀ i j, 0 ≤ P i j) (i : ι) (j : κ) :
    P i j ≤ a i ∧ P i j ≤ b j :=
  ⟨hP.1 i ▸ Finset.single_le_sum (fun j' _ ↦ h0 i j') (Finset.mem_univ j),
    hP.2 j ▸ Finset.single_le_sum (fun i' _ ↦ h0 i' j) (Finset.mem_univ i)⟩

/-- Summed against a matrix with row sums `a` and column sums `b`, a function `f i + g j` of the
row plus a function of the column gives `∑ i, a i * f i + ∑ j, b j * g j`: only the marginals of
the matrix enter. -/
theorem HasMarginals.sum_sum_mul_add [NonUnitalNonAssocSemiring R]
    {Q : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hQ : HasMarginals Q a b) (f : ι → R) (g : κ → R) :
    ∑ i, ∑ j, Q i j * (f i + g j) = ∑ i, a i * f i + ∑ j, b j * g j := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, hQ.1]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hQ.2]

/-- The mirror of `Matrix.HasMarginals.sum_sum_mul_add`, with the split function on the left. -/
theorem HasMarginals.sum_sum_add_mul [NonUnitalNonAssocSemiring R] {Q : Matrix ι κ R} {a : ι → R}
    {b : κ → R} (hQ : HasMarginals Q a b) (f : ι → R) (g : κ → R) :
    ∑ i, ∑ j, (f i + g j) * Q i j = ∑ i, f i * a i + ∑ j, g j * b j := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hQ.1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hQ.2]

end Matrix
