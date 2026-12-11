/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Exterior multiplication pairing and flatness on `HodgePair`

Over a commutative `ℚ`-algebra `k`, the exterior-algebra coefficient functor
`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp` takes values in flat `ℤ`-modules
(`TauCeti.CommAlgCat.HodgePair.instHasFlatValuesExteriorAddCommGrp`). Over any commutative ring `k`,
multiplication in the exterior algebra defines a natural pairing
`TauCeti.CommAlgCat.HodgePair.exteriorMulPairing :
  exteriorAddCommGrp ⊗ exteriorAddCommGrp ⟶ exteriorAddCommGrp`
that is `k`-bilinear with respect to `TauCeti.CommAlgCat.HodgePair.exteriorAction`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.instHasFlatValuesExteriorAddCommGrp`: `exteriorAddCommGrp` has
  flat values over any commutative `ℚ`-algebra.
* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`,
  `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_app_tmul`: the exterior multiplication pairing.
* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_comp_exteriorAction_left`,
  `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_comp_exteriorAction_right`: `k`-bilinearity of
  `exteriorMulPairing`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.exteriorAlg.mulPairing`), in arbitrary universes
and over any commutative ring / `ℚ`-algebra `k`.
-/

public section

open CategoryTheory Abelian TensorProduct

universe u

namespace TauCeti.CommAlgCat.HodgePair

/-- Over a commutative `ℚ`-algebra, `exteriorAddCommGrp` takes values in flat `ℤ`-modules. -/
instance instHasFlatValuesExteriorAddCommGrp {k : Type u} [CommRing k] [Algebra ℚ k] :
    (exteriorAddCommGrp (k := k)).HasFlatValues :=
  ⟨fun X ↦ by
    let : Module ℚ (exteriorAddCommGrp.obj X) :=
      Module.compHom (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) (algebraMap ℚ k)
    have : HasUniqueDiv (exteriorAddCommGrp.obj X) := .of_module_rat _
    infer_instance⟩

/-- Multiplication in the exterior algebra as a natural pairing on `exteriorAddCommGrp`. -/
noncomputable def exteriorMulPairing {k : Type u} [CommRing k] :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).obj exteriorAddCommGrp ⟶
      exteriorAddCommGrp where
  app X :=
    AddCommGrpCat.ofHom
      (LinearMap.mul' ℤ (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))).toAddMonoidHom
  naturality {X _} g := AddCommGrpCat.tensor_hom_ext fun
      (a : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
      (b : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦
    (map_mul (ExteriorAlgebra.semilinearMap g.mod) a b).symm

/-- Evaluating `exteriorMulPairing` on a pure tensor multiplies the two exterior elements. -/
@[simp]
theorem exteriorMulPairing_app_tmul {k : Type u} [CommRing k] (X : HodgePair.{u} k)
    (a b : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (exteriorMulPairing.app X) (a ⊗ₜ[ℤ] b) = a * b := by
  rfl

/-- `exteriorMulPairing` is `k`-linear in the first argument. -/
theorem exteriorMulPairing_comp_exteriorAction_left {k : Type u} [CommRing k] (c : k) :
    ((objectwiseTensor (HodgePair.{u} k)).map (exteriorAction (k := k) c).asHom).app
        exteriorAddCommGrp ≫ exteriorMulPairing =
      exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X a b ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
      objectwiseTensor.map_app_app_tmul, Functor.moduleScalarAction_app_apply,
      Functor.moduleScalarAction_app_apply]
    exact smul_mul_assoc (β := ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) c a b

/-- `exteriorMulPairing` is `k`-linear in the second argument. -/
theorem exteriorMulPairing_comp_exteriorAction_right {k : Type u} [CommRing k] (c : k) :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).map
        (exteriorAction (k := k) c).asHom ≫ exteriorMulPairing =
      exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X a b ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
      objectwiseTensor.obj_map_app_tmul, Functor.moduleScalarAction_app_apply,
      Functor.moduleScalarAction_app_apply]
    exact mul_smul_comm (β := ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) c a b

end TauCeti.CommAlgCat.HodgePair
