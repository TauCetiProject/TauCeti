/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor.MulPairing

/-!
# The wedge product of the exterior-algebra coefficients on Hodge pairs

The exterior-algebra coefficients `(A, A^ι) ↦ ⋀_A A^ι` on Hodge pairs over `k`
(`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp`) carry the wedge product `⋀ ⊗ ⋀ ⟶ ⋀`, the
multiplication pairing `CategoryTheory.Functor.mulPairing` of the exterior algebra functor. It is
compatible with the action of `k` (`TauCeti.CommAlgCat.HodgePair.exteriorAction`) in each factor.

## Main definitions

* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`: the wedge product `⋀ ⊗ ⋀ ⟶ ⋀`.

## Main results

* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_app_tmul`: the wedge product sends `x ⊗ₜ y` to
  `x * y`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAction_app_apply`: the action of `c : k` is scalar
  multiplication by `c`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAction_map_app_comp_exteriorMulPairing`,
  `TauCeti.CommAlgCat.HodgePair.exteriorAction_obj_map_comp_exteriorMulPairing`: scaling either
  factor by `c : k` before the wedge product is scaling by `c` after it.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Cohomology/Hodge/Site.lean`
  (`CategoryTheory.Functor.mulPairing`, applied to the exterior algebra functor); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- The wedge product `⋀_A A^ι ⊗ ⋀_A A^ι ⟶ ⋀_A A^ι` of the exterior-algebra coefficients on Hodge
pairs, sending `x ⊗ₜ y` to `x * y`: the multiplication pairing `Functor.mulPairing` of the
exterior algebra functor `exteriorAlg`. -/
noncomputable def exteriorMulPairing :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).obj exteriorAddCommGrp ⟶
      exteriorAddCommGrp :=
  -- `exteriorAddCommGrp` is `exteriorAlg` followed by the forgetful functors to `ModuleCat k`
  -- and `AddCommGrpCat`; it agrees with the composite through `RingCat` used by `mulPairing`.
  (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) RingCat.{u}).mulPairing

/-- The wedge product sends `x ⊗ₜ y` to `x * y`. -/
@[simp]
theorem exteriorMulPairing_app_tmul (X : HodgePair.{u} k)
    (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    dsimp% only [Functor.comp_obj, AlgCat.forget₂_module_obj, ModuleCat.forget₂_obj]
    exteriorMulPairing.app X
      (show (((objectwiseTensor _).obj exteriorAddCommGrp).obj exteriorAddCommGrp).obj X from
        x ⊗ₜ y) = x * y :=
  Functor.mulPairing_app_tmul (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) RingCat.{u}) X x y

/-- The action of `c : k` on the exterior-algebra coefficients is scalar multiplication by `c`. -/
theorem exteriorAction_app_apply (c : k) (X : HodgePair.{u} k)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    dsimp% only [Functor.comp_obj, AlgCat.forget₂_module_obj, ModuleCat.forget₂_obj]
    (exteriorAction c).asHom.app X x = c • x :=
  Functor.moduleScalarAction_app_apply (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
    c X x

/-- Scaling the first factor by `c : k` and then taking the wedge product is the wedge product
followed by scaling by `c`. -/
theorem exteriorAction_map_app_comp_exteriorMulPairing (c : k) :
    ((objectwiseTensor _).map (exteriorAction c).asHom).app exteriorAddCommGrp ≫
        exteriorMulPairing = exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, exteriorMulPairing_app_tmul, exteriorAction_app_apply]
    -- The left side is typed through `objectwiseTensor`, so `objectwiseTensor.map_app_app_tmul`
    -- and the evaluation lemmas after it need `erw`.
    erw [objectwiseTensor.map_app_app_tmul, exteriorAction_app_apply, exteriorMulPairing_app_tmul]
    exact smul_mul_assoc c x y

/-- Scaling the second factor by `c : k` and then taking the wedge product is the wedge product
followed by scaling by `c`. -/
theorem exteriorAction_obj_map_comp_exteriorMulPairing (c : k) :
    ((objectwiseTensor _).obj exteriorAddCommGrp).map (exteriorAction c).asHom ≫
        exteriorMulPairing = exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, exteriorMulPairing_app_tmul, exteriorAction_app_apply]
    -- The left side is typed through `objectwiseTensor`, so `objectwiseTensor.obj_map_app_tmul`
    -- and the evaluation lemmas after it need `erw`.
    erw [objectwiseTensor.obj_map_app_tmul, exteriorAction_app_apply, exteriorMulPairing_app_tmul]
    exact mul_smul_comm c x y

end TauCeti.CommAlgCat.HodgePair
