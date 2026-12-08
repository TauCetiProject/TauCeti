/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.Order.Interval.CornerHull
public import TauCeti.Algebra.Order.Interval.Pointwise
public import TauCeti.Numerics.Interval.Box

/-!
# Interval matrix-vector products

A family `J` of nonempty intervals in a preordered type `α`, indexed by matrix entries, determines
the set `TauCeti.matrixBox J` of matrices over `α` whose entries lie in those intervals. When `α` is
a lattice with a multiplication and an ordered addition, the interval matrix-vector product
`TauCeti.intervalMulVec C X` computes the `i`-th coordinate as the finite sum over `j` of the corner
hulls `TauCeti.cornerHull (· * ·) (C i j) (X j)`, the least intervals containing the four products
of endpoints. Over a linearly ordered field such a corner hull is exactly the set of products
(`NonemptyInterval.coe_cornerHull_mul`). Over other scalar types it can be larger: over `ℤ`, the
corner hull for `[2, 3]` and `[2, 3]` is `[4, 9]`, while the products are `4`, `6` and `9`. In a
ring with a linear order satisfying `IsOrderedRing`, every coordinate of a
matrix-vector product therefore lies in the corresponding coordinate of the interval product
whenever the matrix and the vector lie in the given entrywise enclosures. For real matrices indexed
by `Fin m` and `Fin k`, this is the box inclusion
`M *ᵥ x ∈ TauCeti.box (TauCeti.intervalMulVec C X)`.

If the row or column index type is empty, the membership condition for `TauCeti.matrixBox` is
vacuous. With no columns, each coordinate of `TauCeti.intervalMulVec` is the empty sum, hence the
zero interval. Degenerate intervals with equal endpoints require no separate hypothesis.

## Main definitions

* `TauCeti.matrixBox J`: the matrices with entries in the intervals `J i j`.
* `TauCeti.intervalMulVec C X`: the interval matrix-vector product, by interval operations.
* `Matrix.pointMatrix R`: the family of point intervals of the entries of a matrix `R`.

## Main results

* `TauCeti.mem_matrixBox`: membership in `TauCeti.matrixBox J` is equivalent to `M i j ∈ J i j`
  for every entry.
* `TauCeti.matrixBox_def`: over a partial order, `TauCeti.matrixBox J` is the preimage under
  `Matrix.of.symm` of the product over rows and columns of the entry intervals.
* `TauCeti.intervalMulVec_apply`: each coordinate of an interval matrix-vector product is the sum
  of the corner hulls of the entrywise endpoint products.
* `Matrix.pointMatrix_apply`, `Matrix.mem_matrixBox_pointMatrix`: the entries of
  `Matrix.pointMatrix R` are the point intervals of the entries of `R`, and over a partial order a
  matrix belongs to the resulting enclosure exactly when it equals `R`.
* `Matrix.intervalMulVec_pointMatrix_pure`: the interval product of a point matrix and a vector of
  point intervals is the vector of point intervals of the matrix-vector product.
* `TauCeti.mulVec_apply_mem_intervalMulVec`: in a ring with a linear order satisfying
  `IsOrderedRing`, if `M ∈ matrixBox C` and `x j ∈ X j` for every `j`, then
  `(M *ᵥ x) i ∈ intervalMulVec C X i` for every `i`.
* `TauCeti.mulVec_mem_box_intervalMulVec`: for real matrices indexed by `Fin m` and `Fin k`, if
  `M ∈ TauCeti.matrixBox C` and `x ∈ TauCeti.box X`, then
  `M *ᵥ x ∈ TauCeti.box (TauCeti.intervalMulVec C X)`.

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

open scoped Matrix

section Preorder

variable {ι κ α : Type*} [Preorder α]

/-- The matrices with entries in the intervals of an interval matrix. -/
def matrixBox (J : ι → κ → NonemptyInterval α) : Set (Matrix ι κ α) :=
  {M | ∀ i j, M i j ∈ J i j}

/-- Membership in the matrices with entries in an interval matrix is the entrywise membership
condition. -/
@[simp]
theorem mem_matrixBox {J : ι → κ → NonemptyInterval α} {M : Matrix ι κ α} :
    M ∈ matrixBox J ↔ ∀ i j, M i j ∈ J i j :=
  Iff.rfl

end Preorder

/-- Over a partial order, the matrices with entries in an interval matrix correspond, under the
equivalence `Matrix.of` between functions and matrices, to the product over rows and columns of
the entry intervals. -/
theorem matrixBox_def {ι κ α : Type*} [PartialOrder α] (J : ι → κ → NonemptyInterval α) :
    matrixBox J = Matrix.of.symm ⁻¹' Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ (J i j : Set α) := by
  ext M
  simp only [mem_matrixBox, Set.mem_preimage, Set.mem_univ_pi, Matrix.of_symm_apply,
    SetLike.mem_coe]

section IntervalMulVec

variable {ι κ α : Type*} [Fintype κ] [Mul α] [AddCommMonoid α] [Lattice α] [IsOrderedAddMonoid α]

/-- The interval matrix-vector product `C X`, by interval operations: each coordinate is the sum
of the corner hulls of the products of the entries of `C` and `X`. -/
def intervalMulVec (C : ι → κ → NonemptyInterval α) (X : κ → NonemptyInterval α) :
    ι → NonemptyInterval α :=
  fun i ↦ ∑ j, cornerHull (· * ·) (C i j) (X j)

/-- Each coordinate of an interval matrix-vector product is the sum of the corner hulls of the
entrywise endpoint products. -/
@[simp]
theorem intervalMulVec_apply (C : ι → κ → NonemptyInterval α) (X : κ → NonemptyInterval α)
    (i : ι) : intervalMulVec C X i = ∑ j, cornerHull (· * ·) (C i j) (X j) := by
  rw [intervalMulVec]

end IntervalMulVec

end TauCeti

namespace Matrix

open TauCeti

section Preorder

variable {ι κ α : Type*} [Preorder α]

/-- The point interval matrix of a matrix: the family of point intervals of its entries. -/
def pointMatrix (R : Matrix ι κ α) : ι → κ → NonemptyInterval α :=
  fun i j ↦ NonemptyInterval.pure (R i j)

/-- The entries of a point interval matrix are the point intervals of the entries. -/
@[simp]
theorem pointMatrix_apply (R : Matrix ι κ α) (i : ι) (j : κ) :
    pointMatrix R i j = NonemptyInterval.pure (R i j) := by
  rw [pointMatrix]

end Preorder

/-- Over a partial order, a matrix belongs to the enclosure given by a point interval matrix
exactly when it equals the underlying matrix. -/
@[simp high] -- Fires before `TauCeti.mem_matrixBox`, so the normal form is `M = R`.
theorem mem_matrixBox_pointMatrix {ι κ α : Type*} [PartialOrder α] (R M : Matrix ι κ α) :
    M ∈ matrixBox (pointMatrix R) ↔ M = R := by
  simp only [mem_matrixBox, pointMatrix_apply, NonemptyInterval.mem_pure, Matrix.ext_iff]

/-- The interval product of a point interval matrix and a vector of point intervals is the vector
of point intervals of the matrix-vector product. -/
@[simp]
theorem intervalMulVec_pointMatrix_pure {ι κ α : Type*} [Fintype κ] [NonUnitalNonAssocSemiring α]
    [Lattice α] [IsOrderedAddMonoid α] (R : Matrix ι κ α) (x : κ → α) :
    intervalMulVec (pointMatrix R) (fun j ↦ NonemptyInterval.pure (x j)) =
      fun i ↦ NonemptyInterval.pure ((R *ᵥ x) i) := by
  -- The point interval map is additive, and the corner hull of two point intervals is the point
  -- interval of the product.
  have hcorner (a b : α) : cornerHull (· * ·) (NonemptyInterval.pure a) (NonemptyInterval.pure b) =
      NonemptyInterval.pure (a * b) := by
    ext <;> simp
  funext i
  have hsum := map_sum (⟨⟨NonemptyInterval.pure, NonemptyInterval.pure_zero⟩,
    fun a b ↦ (NonemptyInterval.pure_add_pure a b).symm⟩ : α →+ NonemptyInterval α)
    (fun j ↦ R i j * x j) Finset.univ
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hsum
  rw [intervalMulVec_apply, mulVec_apply_eq_sum, hsum]
  simp only [pointMatrix_apply, hcorner]

end Matrix

namespace TauCeti

open scoped Matrix

/-- **Inclusion for matrix-vector products**, coordinatewise. In a ring with a linear order
satisfying `IsOrderedRing`, if `M ∈ matrixBox C` and `x j ∈ X j` for every `j`, then every
coordinate `(M *ᵥ x) i` lies in the interval `intervalMulVec C X i`. -/
theorem mulVec_apply_mem_intervalMulVec {ι κ α : Type*} [Fintype κ] [Ring α] [LinearOrder α]
    [IsOrderedRing α] {C : ι → κ → NonemptyInterval α} {X : κ → NonemptyInterval α}
    {M : Matrix ι κ α} (hM : M ∈ matrixBox C) {x : κ → α} (hx : ∀ j, x j ∈ X j) (i : ι) :
    (M *ᵥ x) i ∈ intervalMulVec C X i := by
  rw [Matrix.mulVec_apply_eq_sum, intervalMulVec_apply]
  exact NonemptyInterval.sum_mem_sum fun j _ ↦
    NonemptyInterval.mul_mem_cornerHull (mem_matrixBox.mp hM i j) (hx j)

/-- **Inclusion for matrix-vector products.** If `M ∈ matrixBox C` and `x ∈ box X`, then
`M *ᵥ x ∈ box (intervalMulVec C X)`. -/
theorem mulVec_mem_box_intervalMulVec {m k : ℕ} {C : Fin m → Fin k → NonemptyInterval ℝ}
    {X : Fin k → NonemptyInterval ℝ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : M ∈ matrixBox C) {x : Fin k → ℝ} (hx : x ∈ box X) :
    M *ᵥ x ∈ box (intervalMulVec C X) :=
  mem_box.mpr (mulVec_apply_mem_intervalMulVec hM (mem_box.mp hx))

end TauCeti
