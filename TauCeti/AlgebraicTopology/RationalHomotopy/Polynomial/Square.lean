/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.FiberProduct
public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy

import TauCeti.AlgebraicTopology.RationalHomotopy.PathObject

/-!
# Edge restrictions and the diagonal of the polynomial square

The diagonal pullback sends both coordinate functions to the interval coordinate, and both
coordinate differentials to its differential. The two coordinate evaluations agree at their
common corner, and any pair of forms with this compatibility extends to a square form. So the
restriction to two adjacent edges, with values in the pairs of forms agreeing at the corner, is
surjective; in characteristic zero it is moreover a quasi-isomorphism. For the edges `t = 0` and
`s = 1` this is the morphism `Λ(s, ds) ⊗ Λ(t, dt) → Λ(s, ds) ×_K Λ(t, dt)` underlying transitivity
of polynomial homotopy: two homotopies which can be composed are forms on these two edges.

## Main definitions

* `TauCeti.PolynomialInterval.diagonal`: the diagonal pullback.
* `TauCeti.PolynomialInterval.firstEval`: evaluation of the first coordinate.
* `TauCeti.PolynomialInterval.edgeRestriction`: the restriction to two adjacent edges.

## Main results

* `TauCeti.PolynomialInterval.edgeRestriction_surjective` and
  `TauCeti.PolynomialInterval.edgeRestriction_cohomologyMap_bijective`: the restriction to two
  adjacent edges is a surjective quasi-isomorphism.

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
    (fun c ↦ ⟨algebraMap K _ c, AlgHomClass.commutes (eval b) c⟩) (eval_cohomologyMap_bijective b)
    (tensorEval_cohomologyMap_bijective (isDGAlgebra K) b) _ _

end TauCeti.PolynomialInterval
