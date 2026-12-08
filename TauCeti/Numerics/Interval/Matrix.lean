/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.Order.Interval.CornerHull
public import TauCeti.Algebra.Order.Interval.Pointwise
public import TauCeti.Numerics.Interval.Expression

/-!
# Interval matrix-vector products

A family `J` of nonempty real intervals indexed by matrix entries determines the set
`TauCeti.realIntervalMatrix J` of real matrices whose entries lie in those intervals. The interval
matrix-vector product `TauCeti.intervalMulVec C X` computes each coordinate as a finite sum of
exact scalar interval products. The real matrix-vector product therefore lies in the interval
product whenever the matrix and vector lie in the given entrywise enclosures.

If the row or column index type is empty, the membership condition for `TauCeti.realIntervalMatrix`
is vacuous. With no columns, each coordinate of `TauCeti.intervalMulVec` is the empty sum, hence the
zero interval. Degenerate intervals with equal endpoints require no separate hypothesis.

## Main results

* `TauCeti.mem_realIntervalMatrix`: membership in `TauCeti.realIntervalMatrix J` is equivalent to
  `M i j ∈ J i j` for every entry.
* `TauCeti.intervalMulVec_apply`: each coordinate of an interval matrix-vector product is the sum
  of the entrywise interval products.
* `Matrix.pointMatrix_apply`, `Matrix.mem_realIntervalMatrix_pointMatrix`: the entries of
  `Matrix.pointMatrix R` are the point intervals of the entries of `R`, and a matrix belongs to the
  resulting enclosure exactly when it equals `R`.
* `TauCeti.mulVec_mem_box_intervalMulVec_of_fintype`: over any finite column index type, if
  `M ∈ TauCeti.realIntervalMatrix C` and `x ∈ TauCeti.box X`, then
  `M *ᵥ x ∈ TauCeti.box (TauCeti.intervalMulVec C X)`.
* `TauCeti.mulVec_mem_box_intervalMulVec`: the same inclusion for indices `Fin m` and `Fin k`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (9.3), p. 326.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalLinearSystems.lean`,
  `ConvexAnalysis.IntervalArith.mulVec_mem_box`, Apache-2.0. Its coordinatewise finite-sum
  membership argument is used for the inclusion theorem.
-/

public section

noncomputable section

namespace TauCeti

open scoped Interval Matrix Pointwise

/-- The real matrices with entries in an interval matrix. -/
def realIntervalMatrix {ι κ : Type*} (J : ι → κ → NonemptyInterval ℝ) : Set (Matrix ι κ ℝ) :=
  {M | ∀ i j, M i j ∈ J i j}

/-- Membership in an interval matrix is the entrywise membership condition. -/
@[simp]
theorem mem_realIntervalMatrix {ι κ : Type*} {J : ι → κ → NonemptyInterval ℝ}
    {M : Matrix ι κ ℝ} : M ∈ realIntervalMatrix J ↔ ∀ i j, M i j ∈ J i j :=
  Iff.rfl

/-- The interval matrix–vector product `C X`, by interval operations. -/
def intervalMulVec {ι κ : Type*} [Fintype κ] (C : ι → κ → NonemptyInterval ℝ)
    (X : κ → NonemptyInterval ℝ) : ι → NonemptyInterval ℝ :=
  fun i ↦ ∑ j, cornerHull (· * ·) (C i j) (X j)

/-- Each coordinate of an interval matrix-vector product is the sum of its interval products. -/
@[simp]
theorem intervalMulVec_apply {ι κ : Type*} [Fintype κ] (C : ι → κ → NonemptyInterval ℝ)
    (X : κ → NonemptyInterval ℝ) (i : ι) :
    intervalMulVec C X i = ∑ j, cornerHull (· * ·) (C i j) (X j) := by
  rw [intervalMulVec]

end TauCeti

namespace Matrix

open TauCeti

/-- The point interval matrix of a real matrix. -/
def pointMatrix {ι κ : Type*} (R : Matrix ι κ ℝ) : ι → κ → NonemptyInterval ℝ :=
  fun i j ↦ NonemptyInterval.pure (R i j)

/-- The entries of a point interval matrix are the point intervals of the entries. -/
@[simp]
theorem pointMatrix_apply {ι κ : Type*} (R : Matrix ι κ ℝ) (i : ι) (j : κ) :
    pointMatrix R i j = NonemptyInterval.pure (R i j) := by
  rw [pointMatrix]

/-- A matrix belongs to a point interval matrix exactly when it equals the underlying matrix. -/
@[simp high] -- Fires before `TauCeti.mem_realIntervalMatrix`, so the normal form is `M = R`.
theorem mem_realIntervalMatrix_pointMatrix {ι κ : Type*} (R M : Matrix ι κ ℝ) :
    M ∈ realIntervalMatrix (pointMatrix R) ↔ M = R := by
  constructor
  · intro h
    funext i j
    have hij := mem_realIntervalMatrix.mp h i j
    rw [pointMatrix_apply, NonemptyInterval.mem_pure] at hij
    exact hij
  · rintro rfl
    exact mem_realIntervalMatrix.2 fun i j ↦ by
      rw [pointMatrix_apply]
      exact NonemptyInterval.mem_pure_self _

end Matrix

namespace TauCeti

open scoped Matrix

/-- **Inclusion for matrix–vector products.** Over any finite column index type, if
`M ∈ realIntervalMatrix C` and `x ∈ box X`, then `M *ᵥ x ∈ box (intervalMulVec C X)`. -/
theorem mulVec_mem_box_intervalMulVec_of_fintype {ι κ : Type*} [Fintype κ]
    {C : ι → κ → NonemptyInterval ℝ} {X : κ → NonemptyInterval ℝ} {M : Matrix ι κ ℝ}
    (hM : M ∈ realIntervalMatrix C) {x : κ → ℝ} (hx : x ∈ box X) :
    M *ᵥ x ∈ box (intervalMulVec C X) := by
  refine mem_box.mpr fun i ↦ ?_
  rw [Matrix.mulVec_apply_eq_sum, intervalMulVec_apply]
  exact NonemptyInterval.sum_mem_sum fun j _ ↦
    NonemptyInterval.mul_mem_cornerHull (mem_realIntervalMatrix.mp hM i j) (mem_box.mp hx j)

/-- **Inclusion for matrix–vector products.** If `M ∈ realIntervalMatrix C` and `x ∈ box X`, then
`M *ᵥ x ∈ box (intervalMulVec C X)`. -/
theorem mulVec_mem_box_intervalMulVec {m k : ℕ} {C : Fin m → Fin k → NonemptyInterval ℝ}
    {X : Fin k → NonemptyInterval ℝ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : M ∈ realIntervalMatrix C) {x : Fin k → ℝ} (hx : x ∈ box X) :
    M *ᵥ x ∈ box (intervalMulVec C X) :=
  mulVec_mem_box_intervalMulVec_of_fintype hM hx

end TauCeti
