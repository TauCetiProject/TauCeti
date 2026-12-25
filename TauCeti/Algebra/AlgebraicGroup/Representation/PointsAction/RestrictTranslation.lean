/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# The coaction of a representation on translates of a subgroup

Let `N → L` be a homomorphism of affine groups with restriction of functions `f : C → D`, let `g` be
an `R`-point of `L`, and let `M` be a representation of `L`, that is, a `C`-comodule. This file
computes the restrictions of the function `l ↦ l • m` on `L` to the translates `N * g` and `g * N`
in terms of the restriction `TauCeti.Comodule.corestrictCoact` of `M` to `N` and the action
`TauCeti.Comodule.basePointsRepresentation` of `g` on `M`.

## Main results

* `BialgHom.lTensor_restrictMulRight_coact`: on `N * g` the function is `n ↦ n • (g • m)`.
* `BialgHom.lTensor_restrictMulLeft_coact`: on `g * N` the function is `n ↦ g • (n • m)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.7.
-/

public section

open Coalgebra TensorProduct WithConv TauCeti TauCeti.Comodule TauCeti.HopfAlgebra

namespace BialgHom

variable {R C D M : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] [AddCommMonoid M] [Module R M] [Comodule R C M]
  (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))

/-- `n • (g • m)`, as a function of `n`, is obtained from the function `l ↦ l • m` on `L` by
restriction to the translate `N * g`. -/
theorem lTensor_restrictMulRight_coact (m : M) :
    (f.restrictMulRight g).toLinearMap.lTensor M (coact m) =
      corestrictCoact f.toCoalgHom (basePointsRepresentation (H := C) M g m) := by
  have h : (f.restrictMulRight g).toLinearMap = (f : C →ₐ[R] D).toLinearMap ∘ₗ
      LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ comul := by
    ext x
    simp [restrictMulRight_apply, rightTranslationAlgHom_apply_eq_tensorComponent]
  rw [corestrictCoact_apply, basePointsRepresentation_apply_eq_tensorComponent,
    ← coactComponent_apply, coact_coactComponent, h, ← LinearMap.lTensor_def,
    ← LinearMap.lTensor_comp_apply, toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap]

/-- `g • (n • m)`, as a function of `n`, is obtained from the function `l ↦ l • m` on `L` by
restriction to the translate `g * N`. -/
theorem lTensor_restrictMulLeft_coact (m : M) :
    (f.restrictMulLeft g).toLinearMap.lTensor M (coact m) =
      (basePointsRepresentation (H := C) M g).rTensor D (corestrictCoact f.toCoalgHom m) := by
  have h : (f.restrictMulLeft g).toLinearMap = (f : C →ₐ[R] D).toLinearMap ∘ₗ
      (TensorProduct.lid R C).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor C ∘ₗ comul := by
    ext x
    simp [restrictMulLeft_apply, leftTranslationAlgEquiv_apply]
  have hg : basePointsRepresentation (H := C) M g = coactComponent g.ofConv.toLinearMap := by
    ext m
    rw [basePointsRepresentation_apply_eq_tensorComponent, coactComponent_apply]
  rw [corestrictCoact_apply, h, LinearMap.lTensor_comp_apply, ← rTensor_coactComponent_coact, hg,
    ← LinearMap.lTensor_def, toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
    LinearMap.lTensor_rTensor_comm]

end BialgHom
