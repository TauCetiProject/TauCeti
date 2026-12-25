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

* `BialgHom.restrictMulRight_apply_eq_basePointsRepresentation`: the function `n ↦ x (n * g)` is the
  restriction to `N` of the translate of `x` by `g`.
* `BialgHom.lTensor_restrictMulRight_coact`: on `N * g` the function is `n ↦ n • (g • m)`.
* `BialgHom.lTensor_restrictMulLeft_coact`: on `g * N` the function is `n ↦ g • (n • m)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.7.
-/

public section

open Coalgebra TensorProduct WithConv TauCeti TauCeti.Comodule

namespace BialgHom

variable {R C D M : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] [AddCommMonoid M] [Module R M] [Comodule R C M]
  (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))

/-- The function `n ↦ x (n * g)` on `N` is the restriction to `N` of the translate `l ↦ x (l * g)`,
which is the image of `x` under the action of `g` on the regular representation of `L`. -/
theorem restrictMulRight_apply_eq_basePointsRepresentation (x : C) :
    f.restrictMulRight g x = f (basePointsRepresentation (H := C) C g x) := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_restrictMulRight, LinearMap.comp_apply,
    LinearMap.comp_apply, basePointsRepresentation_apply_eq_tensorComponent, instSelf_coact,
    AlgHom.toLinearMap_apply, coe_toAlgHom]

/-- The identity `n * (g * h) = (n * g) * h`, applied to a function `x` on `L`. -/
theorem restrictMulRight_mul_apply (h : WithConv (C →ₐ[R] R)) (x : C) :
    f.restrictMulRight (g * h) x =
      f.restrictMulRight g (basePointsRepresentation (H := C) C h x) := by
  rw [restrictMulRight_apply_eq_basePointsRepresentation,
    restrictMulRight_apply_eq_basePointsRepresentation, map_mul, mul_apply_eq_comp]

/-- `n • (g • m)`, as a function of `n`, is obtained from the function `l ↦ l • m` on `L` by
restriction to the translate `N * g`. -/
theorem lTensor_restrictMulRight_coact (m : M) :
    (f.restrictMulRight g).toLinearMap.lTensor M (coact m) =
      corestrictCoact f.toCoalgHom (basePointsRepresentation (H := C) M g m) := by
  rw [corestrictCoact_apply, basePointsRepresentation_apply_eq_tensorComponent,
    ← coactComponent_apply, coact_coactComponent, toLinearMap_restrictMulRight,
    ← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply, CoalgHom.toLinearMap_eq_ofClass,
    toCoalgHom_toLinearMap, AlgHom.toLinearMap_eq_coe, toAlgHom_toLinearMap]

/-- `g • (n • m)`, as a function of `n`, is obtained from the function `l ↦ l • m` on `L` by
restriction to the translate `g * N`. -/
theorem lTensor_restrictMulLeft_coact (m : M) :
    (f.restrictMulLeft g).toLinearMap.lTensor M (coact m) =
      (basePointsRepresentation (H := C) M g).rTensor D (corestrictCoact f.toCoalgHom m) := by
  have h : basePointsRepresentation (H := C) M g =
      coactComponent g.ofConv.toLinearMap := by
    ext m
    rw [basePointsRepresentation_apply_eq_tensorComponent, coactComponent_apply]
  rw [corestrictCoact_apply, toLinearMap_restrictMulLeft, LinearMap.lTensor_comp_apply,
    ← rTensor_coactComponent_coact, h, ← LinearMap.lTensor_def, CoalgHom.toLinearMap_eq_ofClass,
    toCoalgHom_toLinearMap, AlgHom.toLinearMap_eq_coe, toAlgHom_toLinearMap,
    LinearMap.lTensor_rTensor_comm]

end BialgHom
