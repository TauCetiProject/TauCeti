/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk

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

/-- Sheafification inverts the exterior power of any morphism that is bijective on all stalks. -/
theorem isIso_sheafification_map_exteriorPower_map (n : ℕ)
    {Q : PresheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R).obj} (f : P ⟶ Q)
    (hf : ∀ x : X, Function.Bijective (stalkMapCommRing (S := R.obj) x f)) :
    IsIso ((F).map ((E n).map f)) := by
  refine (SheafOfModules.isIso_iff_forall_bijective_stalkMap _).mpr fun x ↦ ?_
  let g := (E n).map f
  let e := ((E n).obj P).sheafificationStalkEquiv R x
  let e' := ((E n).obj Q).sheafificationStalkEquiv R x
  have h : (⇑e' ∘ ⇑(stalkMapCommRing (S := R.obj) x g)) =
      (⇑(stalkMapCommRing (S := R.obj) x ((F).map g).val) ∘ ⇑e) :=
    congrArg (fun l ↦ l.toFun) (((E n).obj P).sheafificationStalkEquiv_naturality R x g)
  have hb : Function.Bijective (stalkMapCommRing (S := R.obj) x ((F).map g).val) :=
    (Function.Bijective.of_comp_iff _ e.bijective).mp
      (h ▸ e'.bijective.comp (P.bijective_stalkMapCommRing_exteriorPower_map x n f (hf x)))
  exact coe_stalkMapCommRing (S := R.obj) x ((F).map g).val ▸ hb

/-- The exterior power of a sheafification is the sheafification of the sectionwise exterior
power, via the map induced by the sheafification unit. -/
def sheafificationExteriorPowerIso (n : ℕ) :
    (F).obj ((E n).obj P) ≅ (SheafOfModules.exteriorPower R n).obj ((F).obj P) :=
  let η := (sheafificationAdjunction (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P
  have := isIso_sheafification_map_exteriorPower_map R P n η fun x ↦ by
    -- The sheafification stalk equivalence is induced by the unit.
    rw [← P.sheafificationStalkEquiv_toLinearMap R x]
    exact (P.sheafificationStalkEquiv R x).bijective
  asIso ((F).map ((E n).map η)) ≪≫ (SheafOfModules.exteriorPowerIso n ((F).obj P)).symm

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
@[simp↓]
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
  -- The section ring is written via its underlying ring sheaf on the left.
  erw [SheafOfModules.exteriorPowerMk_def (R := R)]
  -- Evaluate the composite at the section before applying naturality of the unit.
  change (SheafOfModules.exteriorPowerIso n ((F).obj P)).inv.val.app U
      (((F).map g).val.app U ((adj.unit.app ((E n).obj P)).app U w)) = _
  rw [← h]
  have hg : g.app U w = ModuleCat.exteriorPower.mk (R := R.obj.obj U)
      (fun i ↦ (adj.unit.app P).app U (m i)) :=
    ModuleCat.exteriorPower.map_mk _ _
  rw [hg]
  -- Restriction along the identity leaves the section types of the wedge factors unchanged.
  rfl

end

end PresheafOfModules
