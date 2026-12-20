/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Pullback of sheaves of modules

For a continuous functor between small sites and a morphism `φ : S ⟶ F_* R` of sheaves of
rings, `TauCeti.SheafOfModules.isRightAdjoint_pushforward_hom` supplies a right adjoint
instance for pushforward along the underlying presheaf map. Mathlib then gives a right adjoint
instance for sheaf pushforward, so `SheafOfModules.pullback φ` is available on small sites.

The resulting pullback functor is additive (`SheafOfModules.additive_pullback`).

Along a final continuous functor of sites, pullback of sheaves of modules preserves the unit:
`TauCeti.SheafOfModules.pullbackObjUnitIso φ` is the isomorphism `φ^* S ≅ R` given by Mathlib's
comparison map `SheafOfModules.pullbackObjUnitToUnit φ`.
-/

public section

open CategoryTheory Limits

universe u

noncomputable section

section SmallSites

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

-- The projection to the underlying presheaves hides the site functor from instance search.
/-- Pushforward of presheaves of modules along the underlying map of a morphism of ringed
small sites is a right adjoint. The coefficient rings need not be commutative. -/
instance (priority := low) TauCeti.SheafOfModules.isRightAdjoint_pushforward_hom :
    (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward (F := F) φ.hom

/-- Pullback of modules along a morphism of ringed small sites is additive. -/
instance SheafOfModules.additive_pullback :
    (SheafOfModules.pullback.{u} φ).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (SheafOfModules.pullback.{u} φ)
  Functor.additive_of_preservesBinaryBiproducts _

end SmallSites

namespace TauCeti.SheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(_root_.SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final]

/-- Pullback of sheaves of modules along a final continuous functor of sites preserves the unit:
`φ^* S ≅ R`, the isomorphism being Mathlib's comparison map
`SheafOfModules.pullbackObjUnitToUnit φ`. -/
@[expose] def pullbackObjUnitIso :
    (_root_.SheafOfModules.pullback.{u} φ).obj (_root_.SheafOfModules.unit S) ≅
      _root_.SheafOfModules.unit R :=
  asIso (_root_.SheafOfModules.pullbackObjUnitToUnit φ)

@[simp]
lemma pullbackObjUnitIso_hom :
    (pullbackObjUnitIso φ).hom = _root_.SheafOfModules.pullbackObjUnitToUnit φ :=
  rfl

end TauCeti.SheafOfModules

namespace SheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(pushforward.{u} φ).IsRightAdjoint]

/-- On sections coming from the adjunction unit, the unit comparison acts by the ring map. -/
lemma pullbackObjUnitToUnit_val_app_unit_val_app (U : Cᵒᵖ) (r : S.obj.obj U) :
    (pullbackObjUnitToUnit φ).val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (unit S)).val.app U r) =
        φ.hom.app U r := by
  have h := pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
  rw [Adjunction.homEquiv_unit] at h
  -- For ModuleCat.comp_apply to match, view the coefficient as a section of the unit module.
  have e := congrArg (fun g ↦ g.val.app U (show (unit S).val.obj U from r)) h
  rw [comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, pushforward_map_val] at e
  exact (PresheafOfModules.pushforward_map_app_apply φ.hom
    (pullbackObjUnitToUnit φ).val U _).symm.trans
      (e.trans (unitToPushforwardObjUnit_val_app_apply φ r))

end SheafOfModules

end
