/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Sheafification of exterior powers

Sheafifying the sectionwise exterior power of a module presheaf gives the exterior power
of its sheafification. The comparison induced by the unit is an isomorphism since exterior
powers and sheafification both commute with stalks.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace PresheafOfModules

universe u

noncomputable section

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (P : PresheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R).obj)

local notation "F" => sheafification (𝟙 (CategoryTheory.ObjectProperty.FullSubcategory.obj
  (TauCeti.SheafOfModules.ringCatSheaf R)))
local notation "E" => PresheafOfModulesOfCommRing.exteriorPower
  (R := CategoryTheory.ObjectProperty.FullSubcategory.obj R)

/-- The exterior power of the sheafification unit is bijective on stalks. -/
theorem bijective_stalkMap_exteriorPower_unit (n : ℕ) (x : X) :
    Function.Bijective (stalkMapCommRing (S := R.obj) x
      ((E n).map
        ((sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
          P))) := by
  let e := P.sheafificationStalkEquiv R x
  let η := (sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P
  let Q := (restrictScalars (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj
    ((F).obj P).val
  have he : e.toLinearMap = stalkMapCommRing (S := R.obj) x η :=
    P.sheafificationStalkEquiv_toLinearMap R x
  have hn := P.exteriorPowerStalkEquiv_naturality x n η
  -- Identify the stalk of the identity scalar restriction with the sheafification stalk.
  erw [← he, ← LinearEquiv.exteriorPower_toLinearMap e n] at hn
  apply ((Q.exteriorPowerStalkEquiv x n).bijective.of_comp_iff' _).mp
  have h : (⇑(Q.exteriorPowerStalkEquiv x n) ∘
      ⇑(stalkMapCommRing (S := R.obj) x ((E n).map η))) =
        (⇑(e.exteriorPower n) ∘ ⇑(P.exteriorPowerStalkEquiv x n)) :=
    congrArg (fun l ↦ l.toFun) hn
  rw [h]
  exact (e.exteriorPower n).bijective.comp (P.exteriorPowerStalkEquiv x n).bijective

/-- Sheafification inverts the exterior power of the sheafification unit. -/
theorem isIso_sheafification_map_exteriorPower_unit (n : ℕ) :
    IsIso ((F).map ((E n).map
      ((sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        P))) := by
  refine (SheafOfModules.isIso_iff_forall_bijective_stalkMap _).mpr fun x ↦ ?_
  let η := (sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P
  let g := (E n).map η
  let e := ((E n).obj P).sheafificationStalkEquiv R x
  let Q := (restrictScalars (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj
    ((F).obj P).val
  let e' := ((E n).obj Q).sheafificationStalkEquiv R x
  have h : (⇑e' ∘ ⇑(stalkMapCommRing (S := R.obj) x g)) =
      (⇑(stalkMapCommRing (S := R.obj) x ((F).map g).val) ∘ ⇑e) :=
    congrArg (fun l ↦ l.toFun) (((E n).obj P).sheafificationStalkEquiv_naturality R x g)
  have hb : Function.Bijective (stalkMapCommRing (S := R.obj) x ((F).map g).val) :=
    (Function.Bijective.of_comp_iff _ e.bijective).mp
      (h ▸ e'.bijective.comp (bijective_stalkMap_exteriorPower_unit R P n x))
  exact coe_stalkMapCommRing (S := R.obj) x ((F).map g).val ▸ hb

/-- The exterior power of a sheafification is the sheafification of the sectionwise exterior
power, via the map induced by the sheafification unit. -/
def sheafificationExteriorPowerIso (n : ℕ) :
    (F).obj ((E n).obj P) ≅ (SheafOfModules.exteriorPower R n).obj ((F).obj P) :=
  have := isIso_sheafification_map_exteriorPower_unit R P n
  asIso ((F).map ((E n).map
      ((sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        P))) ≪≫
    (SheafOfModules.exteriorPowerIso n ((F).obj P)).symm

/-- The comparison to the exterior power of the sheafification is induced by sheafifying the
exterior power of the unit. -/
@[simp]
lemma sheafificationExteriorPowerIso_hom (n : ℕ) :
    (sheafificationExteriorPowerIso R P n).hom =
      (F).map ((E n).map
          ((sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            P)) ≫
        (SheafOfModules.exteriorPowerIso n ((F).obj P)).inv :=
  (rfl)

/-- The comparison sends a sheafified local wedge to the wedge of the sheafified factors. -/
theorem sheafificationExteriorPowerIso_hom_val_app_unit_mk (n : ℕ) (U : (Opens X)ᵒᵖ)
    (m : Fin n → P.obj U) :
    let adj := sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
    (sheafificationExteriorPowerIso R P n).hom.val.app U
        ((adj.unit.app ((E n).obj P)).app U (ModuleCat.exteriorPower.mk (R := R.obj.obj U) m)) =
      ((F).obj P).exteriorPowerMk (R := R) U (fun i ↦ (adj.unit.app P).app U (m i)) := by
  dsimp only
  let adj := sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  let Q := (E n).obj ((F).obj P).val
  let g : (E n).obj P ⟶ Q := (E n).map (adj.unit.app P)
  let w := ModuleCat.exteriorPower.mk (R := R.obj.obj U) m
  have h : (adj.unit.app Q).app U (g.app U w) =
      (((F).map g).val.app U) ((adj.unit.app ((E n).obj P)).app U w) := by
    -- Restriction along the identity leaves the section maps unchanged.
    exact congrArg (fun k ↦ k.app U w) (adj.unit.naturality g)
  rw [sheafificationExteriorPowerIso_hom]
  erw [SheafOfModules.exteriorPowerMk_def (R := R)]
  -- Evaluate the composite at the section before applying naturality of the unit.
  change (SheafOfModules.exteriorPowerIso n ((F).obj P)).inv.val.app U
      (((F).map g).val.app U ((adj.unit.app ((E n).obj P)).app U w)) = _
  rw [← h]
  have hg : g.app U w = ModuleCat.exteriorPower.mk (R := R.obj.obj U)
      (fun i ↦ (adj.unit.app P).app U (m i)) :=
    ModuleCat.exteriorPower.map_mk _ _
  rw [hg]
  rfl

end

end PresheafOfModules
