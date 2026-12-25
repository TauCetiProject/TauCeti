/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.FiberProduct
public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy

import TauCeti.AlgebraicTopology.RationalHomotopy.PathObject
import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.TensorProduct

/-!
# Edge restrictions and the diagonal of the polynomial square

The diagonal pullback sends both coordinate functions to the interval coordinate, and both
coordinate differentials to its differential. The two coordinate evaluations agree at their
common corner, and any pair of forms with this compatibility extends to a square form. So the
restriction to two adjacent edges, with values in the pairs of forms agreeing at the corner, is
surjective; in characteristic zero it is moreover a quasi-isomorphism. For the edges `t = 0` and
`s = 1` this is the morphism `Λ(s, ds) ⊗ Λ(t, dt) → Λ(s, ds) ×_K Λ(t, dt)`.

The same holds with coefficients in a differential graded algebra `A`. Write `I = Λ(t, dt)`. Forms
on the square with coefficients in `A` are the elements of `(A ⊗ I) ⊗ I`; restriction to the
diagonal is a morphism `(A ⊗ I) ⊗ I → A ⊗ I`, and restriction to two adjacent edges is a morphism
`(A ⊗ I) ⊗ I → (A ⊗ I) ×_A (A ⊗ I)`. These two morphisms are the ones used to prove that
polynomial homotopy is transitive; `TauCeti.PolynomialInterval.edgeRestriction` is the
coefficient-free analogue, `A = K`, of `TauCeti.PolynomialInterval.tensorEdgeRestriction`.

## Main definitions

* `TauCeti.PolynomialInterval.diagonal`: the diagonal pullback.
* `TauCeti.PolynomialInterval.firstEval`: evaluation of the first coordinate.
* `TauCeti.PolynomialInterval.edgeRestriction`: the restriction to two adjacent edges.
* `TauCeti.PolynomialInterval.tensorDiagonal` and
  `TauCeti.PolynomialInterval.tensorEdgeRestriction`: restriction to the diagonal and to two
  adjacent edges, with coefficients in `A`.

## Main results

* `TauCeti.PolynomialInterval.edgeRestriction_surjective` and
  `TauCeti.PolynomialInterval.edgeRestriction_cohomologyMap_bijective`: the restriction to two
  adjacent edges is a surjective quasi-isomorphism.
* `TauCeti.PolynomialInterval.tensorEdgeRestriction_surjective` and
  `TauCeti.PolynomialInterval.tensorEdgeRestriction_cohomologyMap_bijective`: so is the
  restriction with coefficients in `A`.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, Proposition 1.14.
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti.PolynomialInterval

variable {K : Type*} [Field K]

/-- The diagonal pullback from the polynomial square to the interval: on pure tensors it is
multiplication of polynomial forms. -/
noncomputable def diagonal :
    DGAlgHom (isDGAlgebra_gradedTensorGrading (isDGAlgebra K) (isDGAlgebra K)) (isDGAlgebra K) :=
  dgTensorLift (DGAlgHom.id (isDGAlgebra K)) (DGAlgHom.id (isDGAlgebra K)) fun i j x y ↦ by
    simpa only [DGAlgHom.id_apply, ← Int.negOnePow_def, mul_comm j i] using
      mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading x.property y.property

/-- Diagonal pullback multiplies the two polynomial forms. -/
@[simp]
theorem diagonal_tmul (x y : PolynomialInterval K) :
    diagonal (x ᵍ⊗ₜ[K] y) = x * y := by
  simp [diagonal]

/-- Diagonal pullback restricts to the identity on the first tensor factor. -/
@[simp]
theorem diagonal_comp_dgTensorIncludeLeft :
    diagonal.comp (dgTensorIncludeLeft (isDGAlgebra K) (isDGAlgebra K)) =
      DGAlgHom.id (isDGAlgebra K) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Diagonal pullback restricts to the identity on the second tensor factor. -/
@[simp]
theorem diagonal_comp_dgTensorIncludeRight :
    diagonal.comp (dgTensorIncludeRight (isDGAlgebra K) (isDGAlgebra K)) =
      DGAlgHom.id (isDGAlgebra K) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Evaluation after diagonal pullback evaluates both coordinates at the same point. -/
theorem eval_comp_diagonal (a : K) :
    (eval a).comp diagonal = (eval a).comp (tensorEval (isDGAlgebra K) a) := by
  refine dgTensorAlgHom_ext (hA := isDGAlgebra K) (hB := isDGAlgebra K) ?_ ?_
  · ext x
    simp
  · ext x
    simp [AlgHomClass.commutes]

/-- Evaluation of the first square coordinate, leaving the second interval coordinate. -/
noncomputable def firstEval (a : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading (isDGAlgebra K) (isDGAlgebra K)) (isDGAlgebra K) :=
  dgTensorLift ((isDGAlgebra K).unitHom.comp (eval a)) (DGAlgHom.id (isDGAlgebra K))
    fun i j x y ↦ by
      by_cases hi : i = 0
      · subst hi
        simp [Algebra.commutes]
      · simp [fst_eq_zero_of_mem_trivSqZeroExtGrading x.property hi]

/-- On pure tensors, first-coordinate evaluation scales the second form by the first value. -/
@[simp]
theorem firstEval_tmul (a : K) (x y : PolynomialInterval K) :
    firstEval a (x ᵍ⊗ₜ[K] y) = eval a x • y := by
  simp [firstEval, Algebra.algebraMap_eq_smul_one]

/-- First-coordinate evaluation restricts to scalar evaluation on the first tensor factor. -/
@[simp]
theorem firstEval_comp_dgTensorIncludeLeft (a : K) :
    (firstEval a).comp (dgTensorIncludeLeft (isDGAlgebra K) (isDGAlgebra K)) =
      (isDGAlgebra K).unitHom.comp (eval a) :=
  DGAlgHom.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]

/-- First-coordinate evaluation restricts to the identity on the second tensor factor. -/
@[simp]
theorem firstEval_comp_dgTensorIncludeRight (a : K) :
    (firstEval a).comp (dgTensorIncludeRight (isDGAlgebra K) (isDGAlgebra K)) =
      DGAlgHom.id (isDGAlgebra K) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- The two edge restrictions have the same value at their common corner. -/
theorem eval_comp_tensorEval_eq_eval_comp_firstEval (a b : K) :
    (eval a).comp (tensorEval (isDGAlgebra K) b) = (eval b).comp (firstEval a) := by
  refine dgTensorAlgHom_ext (hA := isDGAlgebra K) (hB := isDGAlgebra K) ?_ ?_
  · ext x
    simp [DGAlgHom.comp_apply]
  · ext x
    simp [DGAlgHom.comp_apply, AlgHomClass.commutes]

/-- Extend edge forms by the sum of their constant extensions, subtracting the corner value. -/
noncomputable def edgeExtend (b : K) (p q : PolynomialInterval K) :
    (trivSqZeroExtGrading K K[X] K[X]) ᵍ⊗[K] (trivSqZeroExtGrading K K[X] K[X]) :=
  p ᵍ⊗ₜ[K] 1 + 1 ᵍ⊗ₜ[K] q - eval b q • (1 ᵍ⊗ₜ[K] 1)

/-- The explicit constant-extension formula for the named edge extension. -/
theorem edgeExtend_def (b : K) (p q : PolynomialInterval K) :
    edgeExtend b p q = p ᵍ⊗ₜ[K] 1 + 1 ᵍ⊗ₜ[K] q - eval b q • (1 ᵍ⊗ₜ[K] 1) := by
  rfl

/-- The constant-extension formula restricts to the first prescribed edge form. -/
@[simp]
theorem tensorEval_edgeExtend (b : K) (p q : PolynomialInterval K) :
    tensorEval (isDGAlgebra K) b (edgeExtend b p q) = p := by
  simp [edgeExtend]

/-- Compatible prescribed edge forms extend to the second edge as well. -/
theorem firstEval_edgeExtend (a b : K) (p q : PolynomialInterval K)
    (hpq : eval a p = eval b q) : firstEval a (edgeExtend b p q) = q := by
  simp [edgeExtend, hpq]

/-- Any two polynomial interval forms agreeing at the corner extend to a square form. -/
theorem exists_tensorEval_eq_and_firstEval_eq (a b : K) (p q : PolynomialInterval K)
    (hpq : eval a p = eval b q) :
    ∃ z, tensorEval (isDGAlgebra K) b z = p ∧ firstEval a z = q := by
  exact ⟨edgeExtend b p q, tensorEval_edgeExtend b p q, firstEval_edgeExtend a b p q hpq⟩

/-- Restriction of forms on the polynomial square to the edge on which the second coordinate is
`b` and the edge on which the first coordinate is `a`, with values in the pairs of forms on the
interval which agree at the common corner `(a, b)`. -/
noncomputable def edgeRestriction (a b : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading (isDGAlgebra K) (isDGAlgebra K))
      (DGAlgHom.isDGAlgebra_fiberProduct (eval a) (eval b)) :=
  DGAlgHom.fiberProductLift (tensorEval (isDGAlgebra K) b) (firstEval a)
    (eval_comp_tensorEval_eq_eval_comp_firstEval a b)

/-- The restriction to two adjacent edges is the pair of the two coordinate evaluations. -/
@[simp]
theorem coe_edgeRestriction_apply (a b : K)
    (z : (trivSqZeroExtGrading K K[X] K[X]) ᵍ⊗[K] (trivSqZeroExtGrading K K[X] K[X])) :
    (edgeRestriction a b z : PolynomialInterval K × PolynomialInterval K) =
      (tensorEval (isDGAlgebra K) b z, firstEval a z) := by
  simp [edgeRestriction]

/-- The first component of the edge restriction evaluates the second coordinate. -/
@[simp]
theorem fiberProductFst_comp_edgeRestriction (a b : K) :
    ((eval a).fiberProductFst (eval b)).comp (edgeRestriction a b) =
      tensorEval (isDGAlgebra K) b := by
  simp [edgeRestriction]

/-- The second component of the edge restriction evaluates the first coordinate. -/
@[simp]
theorem fiberProductSnd_comp_edgeRestriction (a b : K) :
    ((eval a).fiberProductSnd (eval b)).comp (edgeRestriction a b) = firstEval a := by
  simp [edgeRestriction]

/-- The restriction of forms on the polynomial square to two adjacent edges is surjective, in
arbitrary characteristic. -/
theorem edgeRestriction_surjective (a b : K) : Function.Surjective (edgeRestriction a b) := by
  rintro ⟨⟨p, q⟩, hpq⟩
  obtain ⟨z, hz₁, hz₂⟩ :=
    exists_tensorEval_eq_and_firstEval_eq a b p q (DGAlgHom.mem_fiberProduct.1 hpq)
  exact ⟨z, Subtype.ext (by rw [coe_edgeRestriction_apply, hz₁, hz₂])⟩

/-- In characteristic zero the restriction of forms on the polynomial square to two adjacent edges
is a quasi-isomorphism. -/
theorem edgeRestriction_cohomologyMap_bijective [CharZero K] (a b : K) :
    Function.Bijective (edgeRestriction a b).cohomologyMap :=
  DGAlgHom.fiberProductLift_cohomologyMap_bijective
    (fun c ↦ ⟨algebraMap K _ c, by rw [AlgHomClass.commutes, Algebra.algebraMap_self_apply]⟩)
    (eval_cohomologyMap_bijective b)
    (tensorEval_cohomologyMap_bijective (isDGAlgebra K) b) _ _

section Coefficients

variable {A : Type*} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
  {dA : A →ₗ[K] A}

/-- Restriction to the diagonal of forms on the square with coefficients in `A`: the morphism
`(A ⊗ Λ(t, dt)) ⊗ Λ(t, dt) → A ⊗ Λ(t, dt)` multiplying the two interval factors. -/
noncomputable def tensorDiagonal (hA : IsDGAlgebra 𝒜 dA) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading
        (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K))
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) :=
  dgTensorLift (DGAlgHom.id _) (dgTensorIncludeRight hA (isDGAlgebra K)) fun i j z y ↦ by
    rw [DGAlgHom.id_apply, dgTensorIncludeRight_apply, mul_comm j i, ← Int.negOnePow_def]
    exact mul_one_tmul_eq_negOnePow_smul_of_mem_gradedTensorGrading
      mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading z.property y.property

/-- Restriction to the diagonal multiplies by the second interval factor. -/
@[simp]
theorem tensorDiagonal_tmul (hA : IsDGAlgebra 𝒜 dA)
    (z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) (y : PolynomialInterval K) :
    tensorDiagonal hA (z ᵍ⊗ₜ[K] y) = z * (1 : A) ᵍ⊗ₜ[K] y := by
  simp [tensorDiagonal]

/-- Restriction to the diagonal is the identity on forms constant in the second coordinate. -/
@[simp]
theorem tensorDiagonal_comp_dgTensorIncludeLeft (hA : IsDGAlgebra 𝒜 dA) :
    (tensorDiagonal hA).comp (dgTensorIncludeLeft
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K)) = DGAlgHom.id _ :=
  DGAlgHom.ext fun z ↦ by
    rw [DGAlgHom.comp_apply, dgTensorIncludeLeft_apply, tensorDiagonal_tmul,
      ← dgTensorIncludeRight_apply hA (isDGAlgebra K), map_one, mul_one, DGAlgHom.id_apply]

/-- Restriction to the diagonal sends a form in the second coordinate to the same form on the
interval. -/
@[simp]
theorem tensorDiagonal_comp_dgTensorIncludeRight (hA : IsDGAlgebra 𝒜 dA) :
    (tensorDiagonal hA).comp (dgTensorIncludeRight
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K)) =
      dgTensorIncludeRight hA (isDGAlgebra K) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Evaluation at `a` on the diagonal is evaluation of both coordinates at `a`. -/
theorem tensorEval_comp_tensorDiagonal (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorEval hA a).comp (tensorDiagonal hA) = (tensorEval hA a).comp
      (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) a) := by
  refine dgTensorAlgHom_ext (hA := isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))
    (hB := isDGAlgebra K) ?_ ?_
  · simp only [DGAlgHom.comp_assoc, tensorDiagonal_comp_dgTensorIncludeLeft,
      tensorEval_comp_dgTensorIncludeLeft]
  · ext y
    simp [Algebra.algebraMap_eq_smul_one]

/-- Restriction of forms on the square with coefficients in `A` to the edge on which the second
coordinate is `b` and the edge on which the first coordinate is `a`, with values in the pairs of
elements of `A ⊗ Λ(t, dt)` which agree at the common corner `(a, b)`. -/
noncomputable def tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading
        (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K))
      ((tensorEval hA a).isDGAlgebra_fiberProduct (tensorEval hA b)) :=
  DGAlgHom.fiberProductLift (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b)
    (dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)))
    (tensorEval_comp_dgTensorMap_id (tensorEval hA a) b).symm

/-- The restriction to two adjacent edges is the pair of the evaluations of the second and of the
first coordinate. -/
@[simp]
theorem coe_tensorEdgeRestriction_apply (hA : IsDGAlgebra 𝒜 dA) (a b : K)
    (z : gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) ᵍ⊗[K]
      trivSqZeroExtGrading K K[X] K[X]) :
    (tensorEdgeRestriction hA a b z : (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) ×
        (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X])) =
      (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b z,
        dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)) z) := by
  simp [tensorEdgeRestriction]

/-- The first component of the edge restriction evaluates the second coordinate. -/
@[simp]
theorem fiberProductFst_comp_tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    ((tensorEval hA a).fiberProductFst (tensorEval hA b)).comp (tensorEdgeRestriction hA a b) =
      tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b := by
  simp [tensorEdgeRestriction]

/-- The second component of the edge restriction evaluates the first coordinate. -/
@[simp]
theorem fiberProductSnd_comp_tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    ((tensorEval hA a).fiberProductSnd (tensorEval hA b)).comp (tensorEdgeRestriction hA a b) =
      dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)) := by
  simp [tensorEdgeRestriction]

/-- The restriction to two adjacent edges of forms with coefficients in `A` is surjective, in
arbitrary characteristic. -/
theorem tensorEdgeRestriction_surjective (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    Function.Surjective (tensorEdgeRestriction hA a b) := by
  rintro ⟨⟨p, q⟩, hpq⟩
  rw [DGAlgHom.mem_fiberProduct] at hpq
  let ι := dgTensorIncludeLeft hA (isDGAlgebra K)
  let ι₁ := dgTensorIncludeLeft (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))
    (isDGAlgebra K)
  let ι₂ := dgTensorMap ι (DGAlgHom.id (isDGAlgebra K))
  -- The two edge restrictions of the constant extension `ι₂ q` of `q`.
  have h₁ : tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b (ι₂ q) =
      ι (tensorEval hA b q) := by
    simpa only [DGAlgHom.comp_apply] using DFunLike.congr_fun (tensorEval_comp_dgTensorMap_id ι b) q
  have h₂ : dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)) (ι₂ q) = q := by
    rw [← DGAlgHom.comp_apply, ← dgTensorMap_comp, tensorEval_comp_dgTensorIncludeLeft,
      DGAlgHom.comp_id, dgTensorMap_id, DGAlgHom.id_apply]
  -- `(p, q)` is the restriction of the sum of the constant extensions of `p` and `q`, minus the
  -- constant extension of their common value at the corner.
  refine ⟨ι₁ p + ι₂ q - ι₁ (ι (tensorEval hA a p)), Subtype.ext ?_⟩
  rw [coe_tensorEdgeRestriction_apply, Prod.mk.injEq]
  constructor
  · rw [map_sub, map_add, h₁, ← hpq]
    simp [ι₁]
  · rw [map_sub, map_add, h₂]
    simp [ι₁, ι]

/-- In characteristic zero the restriction to two adjacent edges of forms with coefficients in `A`
is a quasi-isomorphism. -/
theorem tensorEdgeRestriction_cohomologyMap_bijective [CharZero K] (hA : IsDGAlgebra 𝒜 dA)
    (a b : K) : Function.Bijective (tensorEdgeRestriction hA a b).cohomologyMap :=
  DGAlgHom.fiberProductLift_cohomologyMap_bijective (tensorEval_surjective hA b)
    (tensorEval_cohomologyMap_bijective hA b) (tensorEval_cohomologyMap_bijective _ b) _ _

end Coefficients

end TauCeti.PolynomialInterval
