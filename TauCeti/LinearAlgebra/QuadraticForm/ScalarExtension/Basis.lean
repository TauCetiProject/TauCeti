/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
public import TauCeti.LinearAlgebra.QuadraticForm.Similitude
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of a quadratic form in coordinates

Let `q` be a quadratic form on an `R`-module `V` with a finite basis `b`, and `A` a commutative
`R`-algebra. There are two descriptions of the extension of `q` to `A`: the form
`q.scalarExtension A` on `A ⊗[R] V`, and, in coordinates, the form `QuadraticForm.baseChangeForm` on
`A^ι` with the coefficients of `q` in the basis `b`. This file proves that the second is the
expression of the first in the basis `b.baseChange A`. It also shows that the nondegeneracy of `q`
defined by the normalized discriminant is preserved by scalar extension. Nothing assumes `2`
invertible.

## Main results

* `QuadraticForm.basisRepr_scalarExtension`: the coordinate expression of `q_A` in the basis
  `b.baseChange A` is the form with the coefficients of the coordinate expression of `q`.
* `QuadraticForm.IsDiscrNondegenerate.scalarExtension`: if `q` is nondegenerate, so is `q_A`.
* `QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_scalarExtension_injective`: if
  moreover `V` is nonzero, the automorphism of a similitude of `q_A` determines its multiplier.
-/

public section

open scoped TensorProduct

namespace QuadraticForm

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] [LinearOrder ι]

/-- **Scalar extension in coordinates.** In the basis `b.baseChange A` of `A ⊗[R] V`, the scalar
extension of `q` is the form on `A^ι` with the coefficients of `q` in the basis `b`. -/
theorem basisRepr_scalarExtension (q : QuadraticForm R V) (b : Module.Basis ι R V) (A : Type*)
    [CommRing A] [Algebra R A] :
    (q.scalarExtension A).basisRepr (b.baseChange A) = baseChangeForm (q.basisRepr b) A := by
  have h : (baseChangeForm (q.basisRepr b) A).comp ((b.baseChange A).equivFun : _ →ₗ[A] _) =
      q.scalarExtension A := by
    refine eq_scalarExtension_iff.mpr fun m ↦ ?_
    have hm : (b.baseChange A).equivFun (1 ⊗ₜ m) = algebraMap R A ∘ b.equivFun m :=
      funext (b.baseChange_equivFun_one_tmul m)
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, hm, baseChangeForm_algebraMap_comp,
      QuadraticMap.basisRepr, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  ext x
  rw [← h, QuadraticMap.basisRepr, QuadraticMap.comp_apply, QuadraticMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The value of `q_A` on the vector of `A ⊗[R] V` with coordinates `x` in the basis
`b.baseChange A` is that of the form on `A^ι` with the coefficients of `q`. -/
theorem scalarExtension_equivFun_symm (q : QuadraticForm R V) (b : Module.Basis ι R V) {A : Type*}
    [CommRing A] [Algebra R A] (x : ι → A) :
    q.scalarExtension A ((b.baseChange A).equivFun.symm x) =
      baseChangeForm (q.basisRepr b) A x := by
  rw [← basisRepr_scalarExtension, QuadraticMap.basisRepr, QuadraticMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- **Nondegeneracy is preserved by scalar extension**, with no assumption on `2`. -/
theorem IsDiscrNondegenerate.scalarExtension {q : QuadraticForm R V} (hq : IsDiscrNondegenerate q)
    (A : Type*) [CommRing A] [Algebra R A] : IsDiscrNondegenerate (q.scalarExtension A) := by
  have := hq.free
  have := hq.finite
  let b := (Module.Free.chooseBasis R V).reindex (Fintype.equivFin _)
  have h := hq.baseChange A (q.toQuadraticMap_toBilin b)
  rwa [LinearMap.BilinForm.toQuadraticMap_baseChange, q.toQuadraticMap_toBilin] at h

/-- **The automorphism of a similitude of `q_A` determines its multiplier**, for a nondegenerate
form `q` on a nonzero module and every `R`-algebra `A`, including the zero algebra. -/
theorem IsDiscrNondegenerate.similitudeToLinearEquiv_scalarExtension_injective [Nontrivial V]
    {q : QuadraticForm R V} (hq : IsDiscrNondegenerate q) (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective (q.scalarExtension A).similitudeToLinearEquiv := by
  have := hq.free
  have := hq.finite
  exact (hq.scalarExtension A).similitudeToLinearEquiv_injective
    ((Module.Free.chooseBasis R V).baseChange A)

end QuadraticForm
