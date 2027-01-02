/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of a quadratic form in coordinates

Let `q` be a quadratic form on an `R`-module `V` with a finite basis `b`, and `A` a commutative
`R`-algebra. There are two descriptions of the extension of `q` to `A`: the form
`q.scalarExtension A` on `A ⊗[R] V`, and, in coordinates, the form `QuadraticForm.baseChangeForm` on
`A^ι` with the coefficients of `q` in the basis `b`. This file proves that the second is the
expression of the first in the basis `b.baseChange A`. Nothing assumes `2` invertible.

## Main results

* `QuadraticForm.basisRepr_scalarExtension`: the coordinate expression of `q_A` in the basis
  `b.baseChange A` is the form with the coefficients of the coordinate expression of `q`.
* `QuadraticForm.scalarExtensionIsometryEquivBasisRepr`: the coordinates in the basis
  `b.baseChange A` are an isometry between the two descriptions.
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

/-- **The coordinates in a basis are an isometry**: the coordinates in the basis `b.baseChange A` of
`A ⊗[R] V`, as an isometry from the scalar extension of `q` to the form on `A^ι` with the
coefficients of `q` in the basis `b`. -/
noncomputable def scalarExtensionIsometryEquivBasisRepr (q : QuadraticForm R V)
    (b : Module.Basis ι R V) (A : Type*) [CommRing A] [Algebra R A] :
    (q.scalarExtension A).IsometryEquiv (baseChangeForm (q.basisRepr b) A) where
  toLinearEquiv := (b.baseChange A).equivFun
  map_app' x := by
    rw [← scalarExtension_equivFun_symm, LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]

/-- `QuadraticForm.scalarExtensionIsometryEquivBasisRepr` takes a vector to its coordinates. -/
@[simp]
theorem scalarExtensionIsometryEquivBasisRepr_apply (q : QuadraticForm R V) (b : Module.Basis ι R V)
    {A : Type*} [CommRing A] [Algebra R A] (x : A ⊗[R] V) :
    q.scalarExtensionIsometryEquivBasisRepr b A x = (b.baseChange A).equivFun x :=
  (rfl)

/-- The inverse of `QuadraticForm.scalarExtensionIsometryEquivBasisRepr` takes coordinates to the
vector with these coordinates. -/
@[simp]
theorem scalarExtensionIsometryEquivBasisRepr_symm_apply (q : QuadraticForm R V)
    (b : Module.Basis ι R V) {A : Type*} [CommRing A] [Algebra R A] (x : ι → A) :
    (q.scalarExtensionIsometryEquivBasisRepr b A).symm x = (b.baseChange A).equivFun.symm x :=
  (rfl)

end QuadraticForm
