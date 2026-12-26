/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Stalks of the pullback where the stalk map of rings is surjective

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces and `y ∈ Y` a point at which the
stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is surjective with kernel `I`, as for a closed immersion. For every
`𝒪_X`-module `G` the stalk of `f^* G` at `y` is then the quotient `G_{f(y)} / I G_{f(y)}`.

## Main results

* `TauCeti.SheafOfModules.toPullbackStalk_surjective`: the map `G_{f(y)} → (f^* G)_y` is surjective.
* `TauCeti.SheafOfModules.toPullbackStalk_eq_zero_iff`: its kernel is `I G_{f(y)}`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (y : Y)

/-- If the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is surjective, so is `G_{f(y)} → (f^* G)_y`. -/
theorem toPullbackStalk_surjective (h : Function.Surjective (ringStalkMap φ y)) :
    Function.Surjective (toPullbackStalk φ G y) := by
  let := stalkAlgebra φ y
  exact fun t ↦ (((pullbackStalkEquiv φ G y).surjective.comp
    (TensorProduct.mk_surjective _ _ _ h)) t).imp fun m hm ↦
      (toPullbackStalk_apply φ G y m).trans hm

/-- If the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is surjective with kernel `I`, the kernel of
`G_{f(y)} → (f^* G)_y` is `I G_{f(y)}`. -/
theorem toPullbackStalk_eq_zero_iff (h : Function.Surjective (ringStalkMap φ y))
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    toPullbackStalk φ G y m = 0 ↔
      m ∈ RingHom.ker (ringStalkMap φ y).hom •
        (⊤ : Submodule ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) _) := by
  let := stalkAlgebra φ y
  have hker := TensorProduct.ker_mk_one_of_surjective
    (M := ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) h
  rw [RingHom.algebraMap_toAlgebra] at hker
  rw [← hker, LinearMap.mem_ker, toPullbackStalk_apply,
    (pullbackStalkEquiv φ G y).map_eq_zero_iff, TensorProduct.mk_apply]

end TauCeti.SheafOfModules
