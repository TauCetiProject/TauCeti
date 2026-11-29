/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Grothendieck
public import TauCeti.CategoryTheory.Grothendieck.Basic

import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Opposite categories of elements of a filtered colimit

For a filtered diagram of functors to types, form the Grothendieck construction of the opposite
categories of elements at each stage. Its comparison to the opposite category of elements of
the pointwise colimit is final. Consequently, a colimit over the latter can be computed as the
colimit of the stagewise colimits.

For the comma diagrams of a presheaf left Kan extension, the type-valued functors are the
families of maps from the chosen object to a base-changed object. The pointwise colimit hypothesis
then expresses descent of maps and descent of equality.

## References

* [Stacks Project, Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35)
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor.Elements

universe u v u' v' w z

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
  {P : J ⥤ C ⥤ Type w}

/-- The opposite categories of elements of a diagram of type-valued functors. -/
abbrev oppositeDiagram (P : J ⥤ C ⥤ Type w) :=
  P ⋙ Functor.elementsFunctor ⋙ Cat.opFunctor

/-- Send each stage element to its image in the cocone point. -/
abbrev oppositeGrothendieckComparison (t : Cocone P) :
    Grothendieck (oppositeDiagram P) ⥤ t.pt.Elementsᵒᵖ :=
  Grothendieck.map (Functor.whiskerRight t.ι (Functor.elementsFunctor ⋙ Cat.opFunctor)) ⋙
    Grothendieck.fromConstant (Cat.of.{v, max u w} t.pt.Elementsᵒᵖ)

/-- The image of a stage object is given by the corresponding colimit injection. -/
@[simp]
theorem oppositeGrothendieckComparison_obj (t : Cocone P)
    (X : Grothendieck (oppositeDiagram P)) :
    (oppositeGrothendieckComparison t).obj X =
      op (t.pt.elementsMk X.fiber.unop.obj
        ((t.ι.app X.base).app X.fiber.unop.obj X.fiber.unop.val)) := by
  unfold oppositeGrothendieckComparison
  rfl

/-- The comparison preserves the underlying morphism of the stage element. -/
@[simp]
theorem oppositeGrothendieckComparison_map_unop_hom (t : Cocone P)
    {X Y : Grothendieck (oppositeDiagram P)} (f : X ⟶ Y) :
    ((oppositeGrothendieckComparison t).map f).unop.hom = f.fiber.unop.hom := by
  -- Project the map of the Grothendieck construction to the fibre of the constant diagram.
  change ((Grothendieck.map (Functor.whiskerRight t.ι
    (Functor.elementsFunctor ⋙ Cat.opFunctor))).map f).fiber.unop.hom = _
  rw [Grothendieck.map_map]
  apply Quiver.Hom.op_inj
  -- The projection forgets both the cocone transport and the value of the element.
  change (π t.pt).op.map (_ ≫ _) = _
  erw [Functor.map_comp]
  erw [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, eqToHom_map]
  simp only [comp_obj, const_obj_obj, comp_map, whiskerRight_app, Cat.Hom.comp_toFunctor, op_obj,
    π_obj, const_obj_map]
  -- The projections of the two transported objects are definitionally the same.
  change 𝟙 (op X.fiber.unop.obj) ≫ f.fiber.unop.hom.op = _
  exact Category.id_comp _

/-- The comparison on a fixed stage is the functor on opposite elements induced by its
cocone leg. -/
def ιCompOppositeGrothendieckComparison (t : Cocone P) (j : J) :
    Grothendieck.ι (oppositeDiagram P) j ⋙ oppositeGrothendieckComparison t ≅
      (t.ι.app j).mapElements.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {X Y} f ↦ by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    apply Quiver.Hom.unop_inj
    apply hom_ext
    apply Quiver.Hom.op_inj
    -- Both inclusions retain the same underlying arrow in the source category.
    change ((oppositeGrothendieckComparison t).map
        ((Grothendieck.ι (oppositeDiagram P) j).map f)).unop.hom.op = f.unop.hom.op
    rw [oppositeGrothendieckComparison_map_unop_hom, Grothendieck.ι_map]
    erw [unop_comp, eqToHom_unop]
    change ((π (P.obj j)).map (f.unop ≫ _)).op = _
    erw [Functor.map_comp]
    have hπ {a b : (P.obj j).Elements} (h : a = b) :
        (π (P.obj j)).map (eqToHom h) = eqToHom (congrArg (π (P.obj j)).obj h) := by
      cases h
      simp
    erw [hπ, eqToHom_refl, Category.comp_id]
    rfl)

/-- After forgetting the element, the comparison between the two stage inclusions
has identity components on the underlying source objects. -/
theorem ιCompOppositeGrothendieckComparison_hom_app_proj (t : Cocone P) (j : J)
    (d : (P.obj j).Elementsᵒᵖ) :
    (π t.pt).op.map ((ιCompOppositeGrothendieckComparison t j).hom.app d) =
      𝟙 (op d.unop.obj) := by
  unfold ιCompOppositeGrothendieckComparison
  -- The comparison is assembled with identity component isomorphisms.
  change (π t.pt).op.map (𝟙 _) = _
  rw [Functor.map_id]
  rfl

/-- The comparison from the opposite stage element categories to the opposite elements of
the colimit is final. -/
theorem final_oppositeGrothendieckComparison [IsFilteredOrEmpty J] {t : Cocone P}
    (ht : ∀ X : C, IsColimit (((evaluation C (Type w)).obj X).mapCocone t)) :
    (oppositeGrothendieckComparison t).Final := by
  refine ⟨fun W ↦ ?_⟩
  let T := oppositeGrothendieckComparison t
  let ev := (evaluation C (Type w)).obj W.unop.obj
  let hW := ht W.unop.obj
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hW W.unop.val
  let A : Grothendieck (oppositeDiagram P) :=
    ⟨j, op ((P.obj j).elementsMk W.unop.obj a)⟩
  let p : W ⟶ T.obj A :=
    (homMk (x := (T.obj A).unop) (y := W.unop) (𝟙 W.unop.obj) (by
      -- The stage representative and the original element lie over the same base object.
      change t.pt.map (𝟙 W.unop.obj) ((t.ι.app j).app W.unop.obj a) = W.unop.val
      rw [Functor.map_id]
      exact ha)).op
  let O : StructuredArrow W T := StructuredArrow.mk p
  have : Nonempty (StructuredArrow W T) := ⟨O⟩
  have z (U : StructuredArrow W T) : Zigzag O U := by
    let g := U.hom.unop.hom
    have hU : (t.ι.app U.right.base).app W.unop.obj
        ((P.obj U.right.base).map g U.right.fiber.unop.val) = W.unop.val :=
      ((t.ι.app U.right.base).naturality_apply g U.right.fiber.unop.val).trans U.hom.unop.map_val
    have hEq : (ev.mapCocone t).ι.app j a =
        (ev.mapCocone t).ι.app U.right.base ((P.obj U.right.base).map g U.right.fiber.unop.val) :=
      ha.trans hU.symm
    -- Realize the equality in the pointwise colimit at a common later stage.
    obtain ⟨k, jk, uk, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hW).mp hEq
    let R := U.right.transport uk
    let q : U.right ⟶ R := U.right.toTransport uk
    let m : A ⟶ R :=
      ⟨jk, (homMk (x := R.fiber.unop)
        (y := (((oppositeDiagram P).map jk).toFunctor.obj A.fiber).unop) g (by
          exact ((P.map uk).naturality_apply g U.right.fiber.unop.val).symm.trans hk.symm)).op⟩
    let V : StructuredArrow W T := StructuredArrow.mk (U.hom ≫ T.map q)
    have w : p ≫ T.map m = U.hom ≫ T.map q := by
      apply Quiver.Hom.unop_inj
      apply hom_ext
      have hm : (T.map m).unop.hom = g :=
        oppositeGrothendieckComparison_map_unop_hom t m
      have hq : (T.map q).unop.hom = 𝟙 U.right.fiber.unop.obj :=
        oppositeGrothendieckComparison_map_unop_hom t q
      have hL : ((p ≫ T.map m).unop).hom = g :=
        ((π t.pt).map_comp (T.map m).unop p.unop).trans
          ((congrArg (· ≫ p.unop.hom) hm).trans (Category.comp_id g))
      have hR : ((U.hom ≫ T.map q).unop).hom = g :=
        ((π t.pt).map_comp (T.map q).unop U.hom.unop).trans
          ((congrArg (· ≫ U.hom.unop.hom) hq).trans (Category.id_comp g))
      exact hL.trans hR.symm
    exact (Zigzag.of_hom (StructuredArrow.homMk m w : O ⟶ V)).trans
      (Zigzag.of_inv (StructuredArrow.homMk q rfl : U ⟶ V))
  exact zigzag_isConnected fun U V ↦ (z U).symm.trans (z V)

section Colimits

variable {D : Type*} [Category* D]
  [HasColimitsOfShape J D] [∀ j, HasColimitsOfShape ((oppositeDiagram P).obj j) D]
  {t : Cocone P} [HasColimitsOfShape (t.pt.Elementsᵒᵖ) D]

/-- A colimit indexed by the opposite elements at the cocone point can be computed by taking
the colimit over each stage and then taking the filtered colimit over the stages. -/
noncomputable def colimitOppositeGrothendieckComparisonIso [IsFilteredOrEmpty J]
    (ht : ∀ X : C, IsColimit (((evaluation C (Type w)).obj X).mapCocone t))
    (G : t.pt.Elementsᵒᵖ ⥤ D) :
    colimit (fiberwiseColimit (oppositeGrothendieckComparison t ⋙ G)) ≅ colimit G := by
  have := final_oppositeGrothendieckComparison ht
  exact colimitFiberwiseColimitIso _ ≪≫ Functor.Final.colimitIso _ G

/-- The comparison carries each stage injection to the injection of its colimit element. -/
@[reassoc (attr := simp)]
theorem ι_colimitOppositeGrothendieckComparisonIso_hom [IsFilteredOrEmpty J]
    (ht : ∀ X : C, IsColimit (((evaluation C (Type w)).obj X).mapCocone t))
    (G : t.pt.Elementsᵒᵖ ⥤ D) (j : J) (d : (oppositeDiagram P).obj j) :
    colimit.ι (Grothendieck.ι (oppositeDiagram P) j ⋙
        oppositeGrothendieckComparison t ⋙ G) d ≫
      colimit.ι (fiberwiseColimit (oppositeGrothendieckComparison t ⋙ G)) j ≫
      (colimitOppositeGrothendieckComparisonIso ht G).hom =
    colimit.ι G ((oppositeGrothendieckComparison t).obj ⟨j, d⟩) := by
  have := final_oppositeGrothendieckComparison ht
  simp only [colimitOppositeGrothendieckComparisonIso, Iso.trans_hom,
    ι_colimitFiberwiseColimitIso_hom_assoc]
  exact Functor.Final.ι_colimitIso_hom (oppositeGrothendieckComparison t) G ⟨j, d⟩

end Colimits

end CategoryTheory.Functor.Elements
