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

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Basic
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Pullback of sheaves of modules

For a continuous functor between small sites and a morphism `φ : S ⟶ F_* R` of sheaves of
rings, `TauCeti.SheafOfModules.isRightAdjoint_pushforward_hom` supplies a right adjoint
instance for pushforward along the underlying presheaf map. Mathlib then gives a right adjoint
instance for sheaf pushforward, so `SheafOfModules.pullback φ` is available on small sites.

The resulting pullback functor is additive (`SheafOfModules.additive_pullback`).

Mathlib's comparison map `SheafOfModules.pullbackObjUnitToUnit φ : φ^* S ⟶ R` sends the image of
a section `r` of `S` under the unit of the pullback--pushforward adjunction to `φ r`
(`SheafOfModules.pullbackObjUnitToUnit_val_app_unit_app`).
Along a final continuous functor of sites, pullback of sheaves of modules preserves the unit:
`TauCeti.SheafOfModules.pullbackObjUnitIso φ` is the isomorphism `φ^* S ≅ R` given by Mathlib's
comparison map `SheafOfModules.pullbackObjUnitToUnit φ`.

An invertible site adjunction unit yields an invertible pullback unit.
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

section Unit

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- The comparison `φ^* S ⟶ R` sends the image of a section `r` of `S` over `U` under the unit
of the pullback--pushforward adjunction to `φ r`. -/
lemma SheafOfModules.pullbackObjUnitToUnit_val_app_unit_app (U : Cᵒᵖ) (r : S.obj.obj U) :
    (SheafOfModules.pullbackObjUnitToUnit φ).val.app (F.op.obj U)
        (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app
          (SheafOfModules.unit S)).val.app U r) =
      φ.hom.app U r := by
  -- The adjoint of `pullbackObjUnitToUnit φ` is `unitToPushforwardObjUnit φ`, which is `φ` on
  -- sections.
  have h := congrArg (fun g ↦ g.val.app U r)
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ)
  rw [Adjunction.homEquiv_unit, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    SheafOfModules.unitToPushforwardObjUnit_val_app_apply, SheafOfModules.pushforward_map_val] at h
  -- `h` evaluates the composite of the unit with the presheaf pushforward of
  -- `pullbackObjUnitToUnit φ`, which over `U` is that map over `F U`; `ModuleCat.comp_apply` and
  -- `PresheafOfModules.pushforward_map_app_apply` cannot be rewritten in `h`, because the sections
  -- of `unit S` and those of `S` agree only after unfolding.
  exact h

end Unit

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

end

namespace SheafOfModules

universe v w u₁ v₁ u₂ v₂

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  [Functor.IsContinuous F J K] [Functor.IsContinuous G K J]
  (adj : F ⊣ G) (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat K J).obj S)
  (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom R ≫ (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app R =
      pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp F G J K J
    pushforwardCompHom φ ψ ≫ (Functor.sheafPushforwardContinuousNatTrans adj.unit _ _ _).app S =
      pushforwardIdHom S)

include ψ H₁ H₂ in
/-- If the site adjunction unit is invertible, so is the unit of pullback against
the corresponding pushforward of module sheaves. -/
theorem isIso_pullbackPushforwardAdjunction_unit_of_isIso_unit [IsIso adj.unit]
    [(pushforward.{v} φ).IsRightAdjoint] :
    IsIso (pullbackPushforwardAdjunction.{v} φ).unit := by
  let t : Adjunction.Triple _ (pushforward.{v} φ) _ :=
    ⟨pullbackPushforwardAdjunction φ, pushforwardPushforwardAdj adj φ ψ H₁ H₂⟩
  exact t.isIso_unit_iff_isIso_counit.mpr
    (isIso_pushforwardPushforwardAdj_counit adj φ ψ H₁ H₂)

end Adjunction

end SheafOfModules
