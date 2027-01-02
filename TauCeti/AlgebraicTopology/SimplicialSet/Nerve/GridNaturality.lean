/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridInterpolation
import TauCeti.CategoryTheory.Cartesianization.RestrictionMap

/-!
# Naturality of interpolation under restriction of a grid

Changing the indexing chain for interpolation parameters agrees with
restricting the family of cartesianizations. This applies to arbitrary
monotone maps, without requiring the endpoints to be preserved.
-/

@[expose] public section

open CategoryTheory Cartesianization MonoidalCategory

universe u v w

namespace TauCeti.GridParameters

variable {P R : Type} [LinearOrder P] [OrderTop P] [LinearOrder R] [OrderTop R]

/-- Change the indexing chain on all parameters. -/
def spaceMap (d : P →o R) : space.{w} P ⟶ space R where
  app _ := TypeCat.ofHom fun a ↦ ⟨a.down.map d⟩
  naturality _ _ _ := rfl

variable [OrderBot P] [OrderBot R] [Finite P] [Finite R]

/-- Change the indexing chain on simultaneous boxes. -/
def boxMap (d : P →o R) : (box.{w} P : SSet) ⟶ (box R : SSet) where
  app _ := TypeCat.ofHom fun a ↦ ⟨⟨a.val.down.map d⟩, a.val.down.inBox_map d a.property⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma boxMap_ι (d : P →o R) : boxMap.{w} d ≫ (box R).ι = (box P).ι ≫ spaceMap d := rfl

variable {C : Type u} [Category.{v} C] {F : R × R ⥤ C} {D : P × P ⥤ C}
    (d : P →o R) (e : d.monotone.functor.prod d.monotone.functor ⋙ F = D)

lemma familyGrid_restrict {n : ℕ} (k : Fin (n + 1) ⥤ GridKart F) (z : GridParameters P n) :
    familyGrid (k ⋙ GridKart.restrict d d e) z.grid = familyGrid k (z.map d).grid := by
  rw [grid_map]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  have eq := GridKart.restrict_forget_map_app d d e (k.map f.1) (z.grid.obj x)
  have h := eq =≫ (k.obj y.1).diagram.map
    ((Shape.map (d.prodMap d)).monotone.functor.map (z.grid.map f))
  exact h.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

variable {E₁ E₂ : MorphismProperty C}
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))

@[reassoc]
lemma interpolate_naturality (hF : IsMarkedGrid E₁ E₂ F) (hD : IsMarkedGrid E₁ E₂ D) :
    nerveMap (GridKart.restrict d d e) ▷ space P ≫ hD.interpolate h₁ h₂ =
      nerve (GridKart F) ◁ spaceMap d ≫ hF.interpolate h₁ h₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  exact Subtype.ext (familyGrid_restrict d e a.1 a.2.down)

@[reassoc]
lemma interpolateBox_naturality (hF : IsMarkedGrid E₁ E₂ F) (hD : IsMarkedGrid E₁ E₂ D) :
    nerveMap (GridKart.restrict d d e) ▷ (box P : SSet) ≫ hD.interpolateBox h₁ h₂ =
      nerve (GridKart F) ◁ boxMap d ≫ hF.interpolateBox h₁ h₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  exact Subtype.ext (familyGrid_restrict d e a.1 a.2.val.down)

@[reassoc]
lemma monic_interpolate_naturality (hF : IsMonicGrid E₁ E₂ F) (hD : IsMonicGrid E₁ E₂ D) :
    nerveMap (GridKart.restrict d d e) ▷ space P ≫ hD.interpolate h₁ h₂ =
      nerve (GridKart F) ◁ spaceMap d ≫ hF.interpolate h₁ h₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  exact Subtype.ext (familyGrid_restrict d e a.1 a.2.down)

@[reassoc]
lemma monic_interpolateBox_naturality (hF : IsMonicGrid E₁ E₂ F) (hD : IsMonicGrid E₁ E₂ D) :
    nerveMap (GridKart.restrict d d e) ▷ (box P : SSet) ≫ hD.interpolateBox h₁ h₂ =
      nerve (GridKart F) ◁ boxMap d ≫ hF.interpolateBox h₁ h₂ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  exact Subtype.ext (familyGrid_restrict d e a.1 a.2.val.down)

end TauCeti.GridParameters
