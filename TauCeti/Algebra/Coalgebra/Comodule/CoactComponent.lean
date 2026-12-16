/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Coaction components over cocommutative coalgebras

A linear functional on a cocommutative coalgebra selects a component of a right coaction.
The resulting linear map commutes with the coaction.

## Main results

* `TauCeti.Comodule.coactComponentEndOfCocomm`: a coaction component as a comodule endomorphism.

## References

* Fargues–Scholze, Section IX.2.3, for the motivating application to a torus.
-/

public section

namespace TauCeti.Comodule

open scoped TensorProduct

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Over a cocommutative coalgebra, contraction of the coaction with a linear functional
gives an endomorphism of the right comodule. -/
noncomputable def coactComponentEndOfCocomm [Coalgebra.IsCocomm R C]
    (q : C →ₗ[R] R) : Hom R C M M where
  toLinearMap := coactComponent q
  map_coact := by
    have hflip : LinearMap.tensorComponent (M := C) q =
        (TensorProduct.lid R C).toLinearMap ∘ₗ q.rTensor C ∘ₗ
          (TensorProduct.comm R C C).toLinearMap := by
      refine TensorProduct.ext' fun x y => ?_
      simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul]
    have hcontract :
        LinearMap.tensorComponent (M := C) q ∘ₗ Coalgebra.comul =
          (TensorProduct.lid R C).toLinearMap ∘ₗ q.rTensor C ∘ₗ Coalgebra.comul := by
      apply LinearMap.ext
      intro c
      simp only [hflip, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.comm_comul]
    apply LinearMap.ext
    intro m
    change (coactComponent (M := M) q).rTensor C (coact m) = coact (coactComponent q m)
    rw [rTensor_coactComponent_coact, coact_coactComponent, hcontract]

end TauCeti.Comodule
