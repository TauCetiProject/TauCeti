/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Order.Interval.CornerHull
public import TauCeti.Algebra.Order.Interval.Pointwise
public import TauCeti.Numerics.Interval.Box

import TauCeti.Topology.Instances.Matrix

/-!
# Interval matrix-vector products

A family `J` of nonempty intervals in a preordered type `α`, indexed by matrix entries, determines
the set `TauCeti.matrixBox J` of matrices over `α` whose entries lie in those intervals. It is
nonempty, and under the equivalence `Matrix.of` it is the product of the boxes `TauCeti.box (J i)`
of the rows, so it is compact or convex whenever boxes are (`TauCeti.isCompact_box`,
`TauCeti.convex_box`). When `α` is a lattice with a multiplication and an ordered addition, the
interval matrix-vector product `TauCeti.intervalMulVec C X` computes the `i`-th coordinate as the
finite sum over `j` of the corner hulls `TauCeti.cornerHull (· * ·) (C i j) (X j)`, the least
intervals containing the four products of endpoints. Over a linearly ordered field such a corner
hull is exactly the set of products (`NonemptyInterval.coe_cornerHull_mul`). Over other scalar
types it can be larger: over `ℤ`, the corner hull for `[2, 3]` and `[2, 3]` is `[4, 9]`, while the
products are `4`, `6` and `9`. In a nonunital nonassociative ring with a linear order, ordered
addition and `PosMulMono`, every coordinate of a matrix-vector product therefore lies in the
corresponding coordinate of the interval product whenever the matrix and the vector lie in the
given entrywise enclosures, that is, `M *ᵥ x ∈ TauCeti.box (TauCeti.intervalMulVec C X)`.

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
* `TauCeti.matrixBox_mono`: if `J i j ≤ J' i j` for every entry, then
  `TauCeti.matrixBox J ⊆ TauCeti.matrixBox J'`.
* `TauCeti.fst_mem_matrixBox`: the matrix of lower endpoints `(J i j).fst` lies in
  `TauCeti.matrixBox J`.
* `TauCeti.matrixBox_def`: `TauCeti.matrixBox J` is the preimage under `Matrix.of.symm` of the
  product of the boxes `TauCeti.box (J i)` of the rows.
* `TauCeti.matrixBox_nonempty`: `TauCeti.matrixBox J` is nonempty.
* `TauCeti.isCompact_matrixBox`: in a preordered topological space in which closed intervals are
  compact, `TauCeti.matrixBox J` is compact.
* `TauCeti.convex_matrixBox`: in a preordered module with ordered addition and `PosSMulMono`,
  `TauCeti.matrixBox J` is convex.
* `TauCeti.intervalMulVec_apply`: each coordinate of an interval matrix-vector product is the sum
  of the corner hulls of the entrywise endpoint products.
* `Matrix.pointMatrix_apply`, `Matrix.mem_matrixBox_pointMatrix`: the entries of
  `Matrix.pointMatrix R` are the point intervals of the entries of `R`, and over a partial order a
  matrix belongs to the resulting enclosure exactly when it equals `R`.
* `Matrix.intervalMulVec_pointMatrix_pure`: the interval product of a point matrix and a vector of
  point intervals is the vector of point intervals of the matrix-vector product.
* `TauCeti.mulVec_apply_mem_intervalMulVec`: in a nonunital nonassociative ring with a linear
  order, ordered addition and `PosMulMono`, if `M ∈ matrixBox C` and `x j ∈ X j` for every `j`,
  then `(M *ᵥ x) i ∈ intervalMulVec C X i` for every `i`.
* `TauCeti.mulVec_mem_box_intervalMulVec_of_fintype`: under the same scalar hypotheses, for any row
  type and finite column type, if `M ∈ TauCeti.matrixBox C` and `x ∈ TauCeti.box X`, then
  `M *ᵥ x ∈ TauCeti.box (TauCeti.intervalMulVec C X)`.
* `TauCeti.intervalMulVec_mono`: under the same scalar hypotheses, if `C i j ≤ C' i j` and
  `X j ≤ X' j` for all `i` and `j`, then `intervalMulVec C X i ≤ intervalMulVec C' X' i` for every
  `i`.
* `TauCeti.mulVec_mem_box_intervalMulVec`: the same box inclusion for real matrices indexed by
  `Fin m` and `Fin k`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (9.3), p. 326.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalLinearSystems.lean`,
  `ConvexAnalysis.IntervalArith.mulVec_mem_box`, `ConvexAnalysis.IntervalArith.isCompact_matrixBox`,
  `ConvexAnalysis.IntervalArith.convex_matrixBox` and
  `ConvexAnalysis.IntervalArith.map_fst_mem_matrixBox`, Apache-2.0. Its coordinatewise finite-sum
  membership argument is used for the inclusion theorem. `TauCeti.isCompact_matrixBox` and
  `TauCeti.convex_matrixBox` are scalar generalizations of its compactness and convexity lemmas:
  they pass from real entries to entries in a preordered type, with convexity over any partially
  ordered semiring of scalars; there both follow from the description of the set as the matrix
  interval `ConvexAnalysis.matrixIcc` between the endpoint matrices, here from the boxes of the
  rows. `TauCeti.matrixBox_nonempty` rests on the same witness as `map_fst_mem_matrixBox`, the
  matrix of lower endpoints.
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

/-- Containment of the entry intervals gives containment of the sets of matrices with entries in
them. -/
theorem matrixBox_mono {J J' : ι → κ → NonemptyInterval α} (hJ : ∀ i j, J i j ≤ J' i j) :
    matrixBox J ⊆ matrixBox J' := by
  intro M hM
  refine mem_matrixBox.mpr fun i j ↦ NonemptyInterval.mem_def.mpr ?_
  obtain ⟨hfst, hsnd⟩ := NonemptyInterval.le_def.mp (hJ i j)
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.mem_def.mp (mem_matrixBox.mp hM i j)
  exact ⟨hfst.trans h₁, h₂.trans hsnd⟩

/-- The lower endpoints of the entry intervals form a matrix with entries in them. -/
theorem fst_mem_matrixBox (J : ι → κ → NonemptyInterval α) :
    Matrix.of (fun i j ↦ (J i j).fst) ∈ matrixBox J := by
  refine mem_matrixBox.mpr fun i j ↦ ?_
  rw [Matrix.of_apply, NonemptyInterval.mem_def]
  exact ⟨le_rfl, (J i j).fst_le_snd⟩

/-- The matrices with entries in an interval matrix correspond, under the equivalence `Matrix.of`
between functions and matrices, to the product of the boxes of its rows. -/
theorem matrixBox_def (J : ι → κ → NonemptyInterval α) :
    matrixBox J = Matrix.of.symm ⁻¹' Set.univ.pi fun i ↦ box (J i) := by
  ext M
  simp only [mem_matrixBox, Set.mem_preimage, Set.mem_univ_pi, mem_box, Matrix.of_symm_apply]

/-- The set of matrices with entries in the intervals of an interval matrix is nonempty. -/
theorem matrixBox_nonempty (J : ι → κ → NonemptyInterval α) : (matrixBox J).Nonempty :=
  ⟨_, fst_mem_matrixBox J⟩

end Preorder

/-- In a preordered topological space in which closed intervals are compact, such as `ℝ`, the set of
matrices with entries in the intervals of an interval matrix is compact. -/
theorem isCompact_matrixBox {ι κ α : Type*} [Preorder α] [TopologicalSpace α] [CompactIccSpace α]
    (J : ι → κ → NonemptyInterval α) : IsCompact (matrixBox J) := by
  have h : (Matrix.ofHomeomorph.symm : Matrix ι κ α → ι → κ → α) = Matrix.of.symm :=
    funext Matrix.ofHomeomorph_symm_apply
  rw [matrixBox_def, ← h]
  exact Matrix.ofHomeomorph.symm.isCompact_preimage.mpr
    (isCompact_univ_pi fun i ↦ isCompact_box (J i))

/-- In a preordered module `α` over a partially ordered semiring `𝕜`, with ordered addition and
`PosSMulMono 𝕜 α`, such as a linearly ordered field over itself, the set of matrices with entries
in the intervals of an interval matrix is convex. -/
theorem convex_matrixBox {ι κ 𝕜 α : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid α]
    [Preorder α] [IsOrderedAddMonoid α] [Module 𝕜 α] [PosSMulMono 𝕜 α]
    (J : ι → κ → NonemptyInterval α) : Convex 𝕜 (matrixBox J) := by
  have h : Convex 𝕜 (Set.univ.pi fun i ↦ box (J i)) := convex_pi fun i _ ↦ convex_box (J i)
  rw [matrixBox_def, ← Matrix.coe_ofLinearEquiv_symm (R := 𝕜), ← LinearEquiv.coe_toLinearMap]
  exact h.linear_preimage _

section IntervalMulVec

variable {ι κ α : Type*} [Fintype κ] [Mul α] [AddCommMonoid α] [Lattice α] [IsOrderedAddMonoid α]

/-- The interval matrix-vector product `C X`, by interval operations: each coordinate is the sum
of the corner hulls of the products of the entries of `C` and `X`. -/
def intervalMulVec (C : ι → κ → NonemptyInterval α) (X : κ → NonemptyInterval α) :
    ι → NonemptyInterval α :=
  fun i ↦ ∑ j, cornerHull (· * ·) (C i j) (X j)

/-- Each coordinate of an interval matrix-vector product is the sum of the corner hulls of the
entrywise endpoint products. Like `Matrix.mulVec`, the product is not unfolded by `simp`; the
`simp` lemma `Matrix.intervalMulVec_pointMatrix_pure` evaluates it on point data. -/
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
  funext i
  rw [intervalMulVec_apply, mulVec_apply_eq_sum]
  simp only [pointMatrix_apply, cornerHull_pure_pure, NonemptyInterval.sum_pure]

end Matrix

namespace TauCeti

open scoped Matrix

section Inclusion

variable {ι κ α : Type*} [Fintype κ] [NonUnitalNonAssocRing α] [LinearOrder α]
  [IsOrderedAddMonoid α] [PosMulMono α] {C : ι → κ → NonemptyInterval α}
  {X : κ → NonemptyInterval α} {M : Matrix ι κ α} {x : κ → α}

/-- **Inclusion for matrix-vector products**, coordinatewise. In a nonunital nonassociative ring
with a linear order, ordered addition and `PosMulMono`, if `M ∈ matrixBox C` and `x j ∈ X j` for
every `j`, then every coordinate `(M *ᵥ x) i` lies in the interval `intervalMulVec C X i`. -/
theorem mulVec_apply_mem_intervalMulVec (hM : M ∈ matrixBox C) (hx : ∀ j, x j ∈ X j) (i : ι) :
    (M *ᵥ x) i ∈ intervalMulVec C X i := by
  rw [Matrix.mulVec_apply_eq_sum, intervalMulVec_apply]
  exact sum_mem_sum fun j _ ↦ mul_mem_cornerHull (mem_matrixBox.mp hM i j) (hx j)

/-- **Inclusion for matrix-vector products**, for any row type and finite column type. In a
nonunital nonassociative ring with a linear order, ordered addition and `PosMulMono`, if
`M ∈ matrixBox C` and `x ∈ box X`, then `M *ᵥ x ∈ box (intervalMulVec C X)`. -/
theorem mulVec_mem_box_intervalMulVec_of_fintype (hM : M ∈ matrixBox C) (hx : x ∈ box X) :
    M *ᵥ x ∈ box (intervalMulVec C X) :=
  mem_box.mpr (mulVec_apply_mem_intervalMulVec hM (mem_box.mp hx))

/-- **Monotonicity of the interval matrix-vector product**, coordinatewise. In a nonunital
nonassociative ring with a linear order, ordered addition and `PosMulMono`, if `C i j ≤ C' i j` for
all `i` and `j` and `X j ≤ X' j` for every `j`, then the interval `intervalMulVec C X i` is
contained in `intervalMulVec C' X' i` for every `i`. -/
theorem intervalMulVec_mono {C' : ι → κ → NonemptyInterval α} {X' : κ → NonemptyInterval α}
    (hC : ∀ i j, C i j ≤ C' i j) (hX : ∀ j, X j ≤ X' j) (i : ι) :
    intervalMulVec C X i ≤ intervalMulVec C' X' i := by
  have h (j : κ) := NonemptyInterval.le_def.mp (cornerHull_mul_mono (hC i j) (hX j))
  rw [intervalMulVec_apply, intervalMulVec_apply, NonemptyInterval.le_def]
  simp only [NonemptyInterval.fst_sum, NonemptyInterval.snd_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (h j).1, Finset.sum_le_sum fun j _ ↦ (h j).2⟩

end Inclusion

/-- **Inclusion for matrix-vector products.** If `M ∈ matrixBox C` and `x ∈ box X`, then
`M *ᵥ x ∈ box (intervalMulVec C X)`. This is the specialization of
`mulVec_mem_box_intervalMulVec_of_fintype` to real matrices indexed by `Fin m` and `Fin k`. -/
theorem mulVec_mem_box_intervalMulVec {m k : ℕ} {C : Fin m → Fin k → NonemptyInterval ℝ}
    {X : Fin k → NonemptyInterval ℝ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : M ∈ matrixBox C) {x : Fin k → ℝ} (hx : x ∈ box X) :
    M *ᵥ x ∈ box (intervalMulVec C X) :=
  mulVec_mem_box_intervalMulVec_of_fintype hM hx

end TauCeti
