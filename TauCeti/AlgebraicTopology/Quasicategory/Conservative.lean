/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Conservative functors of quasicategories

Conservativity in the Barr–Beck–Lurie criterion is reflection of isomorphisms on homotopy
categories. For a map of quasicategories this means that the equivalences, or equivalently
the entire core, are detected in the target. For a nerve it recovers ordinary conservativity.

The same test applies to diagrams. Postcomposition with a conservative functor reflects
equivalences of diagrams of any shape, in particular of simplicial bar resolutions. A nonempty
diagram shape also detects conservativity by means of constant diagrams.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5 (the conservativity hypothesis).
-/

public section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X Y K : SSet.{u}}

/-- A functor of quasicategories is conservative exactly when it reflects equivalences of
edges. In the reverse direction, every morphism of the source homotopy category has an edge
representative. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_iff [Quasicategory X] [Quasicategory Y]
    (f : X ⟶ Y) :
    (mapHomotopyCategory f).ReflectsIsomorphisms ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), (e.map f).IsEquivalence → e.IsEquivalence := by
  constructor
  · intro h x y e he
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact (isIso_iff_of_reflects_iso _ (mapHomotopyCategory f)).1
      he.isIso_homotopyCategoryHomMk
  · intro h
    constructor
    intro x y g hg
    induction x with | mk x => ?_
    induction y with | mk y => ?_
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective g
    exact Edge.IsEquivalence.isIso_homotopyCategoryHomMk
      (h e ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 hg))

/-- A functor of quasicategories is conservative exactly when the preimage of the target
core is the source core. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_iff_preimage_core [Quasicategory X]
    [Quasicategory Y] (f : X ⟶ Y) :
    (mapHomotopyCategory f).ReflectsIsomorphisms ↔ Y.core.preimage f = X.core := by
  rw [reflectsIsomorphisms_mapHomotopyCategory_iff]
  constructor
  · intro h
    refine le_antisymm ((le_core_iff _).2 fun s hs ↦ h (Edge.mk' s) ?_)
      ((Subcomplex.image_le_iff _ _ _).1 (image_core_le f))
    exact (Edge.edge_mem_core_iff _).1 hs
  · intro h x y e he
    rw [← Edge.edge_mem_core_iff, ← h]
    exact (Edge.edge_mem_core_iff _).2 he

/-- Evaluation commutes with postcomposition. -/
@[reassoc]
lemma ihom_map_evalAt (x : K _⦋0⦌) (f : X ⟶ Y) :
    (ihom K).map f ≫ evalAt x Y = evalAt x X ≫ f := by
  rw [evalAt_eq, evalAt_eq, Category.assoc, ← ihom.ev_naturality,
    lift_whiskerLeft_assoc, comp_lift_assoc]
  simp

/-- Postcomposition by a conservative functor is conservative on coherent diagrams of any
shape. Only the source needs to be a quasicategory. -/
instance reflectsIsomorphisms_mapHomotopyCategory_ihom_map [Quasicategory X] (K : SSet.{u})
    (f : X ⟶ Y) [(mapHomotopyCategory f).ReflectsIsomorphisms] :
    (mapHomotopyCategory ((ihom K).map f)).ReflectsIsomorphisms where
  reflects {a b} g hg := by
    induction a with | mk a => ?_
    induction b with | mk b => ?_
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective g
    rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
      Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro x
    suffices IsIso (HomotopyCategory.homMk (e.map (evalAt x X ≫ f))) by
      exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
        ((isIso_iff_of_reflects_iso _ (mapHomotopyCategory f)).1 this)
    rw [← ihom_map_evalAt]
    exact (mapHomotopyCategory (evalAt x Y)).map_isIso
      ((mapHomotopyCategory ((ihom K).map f)).map (HomotopyCategory.homMk e))

/-- For nonempty diagram shapes, conservativity of postcomposition suffices. Indeed, constant
diagrams admit evaluation at any vertex as a retraction. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_ihom_map_iff [Quasicategory X]
    (K : SSet.{u}) [K.Nonempty] (f : X ⟶ Y) :
    (mapHomotopyCategory ((ihom K).map f)).ReflectsIsomorphisms ↔
      (mapHomotopyCategory f).ReflectsIsomorphisms := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨x⟩ := ‹K.Nonempty›
  have hconst : mapHomotopyCategory (curry (snd K X)) ⋙ mapHomotopyCategory (evalAt x X) =
      𝟭 X.HomotopyCategory := by
    have hret : curry (snd K X) ≫ evalAt x X = 𝟙 X := by simp
    exact congrArg Cat.Hom.toFunctor (((hoFunctor.map_comp _ _).symm.trans
      (congrArg hoFunctor.map hret)).trans (hoFunctor.map_id X))
  have : (mapHomotopyCategory (curry (snd K X))).ReflectsIsomorphisms := by
    have : (mapHomotopyCategory (curry (snd K X)) ⋙
        mapHomotopyCategory (evalAt x X)).ReflectsIsomorphisms := by
      rw [hconst]
      infer_instance
    exact reflectsIsomorphisms_of_comp _ (mapHomotopyCategory (evalAt x X))
  have hmap : mapHomotopyCategory f ⋙ mapHomotopyCategory (curry (snd K Y)) =
      mapHomotopyCategory (curry (snd K X)) ⋙ mapHomotopyCategory ((ihom K).map f) := by
    have heq : f ≫ curry (snd K Y) = curry (snd K X) ≫ (ihom K).map f := by
      rw [← curry_natural_left, ← curry_natural_right, whiskerLeft_snd]
    exact congrArg Cat.Hom.toFunctor (((hoFunctor.map_comp _ _).symm.trans
      (congrArg hoFunctor.map heq)).trans (hoFunctor.map_comp _ _))
  have : (mapHomotopyCategory f ⋙ mapHomotopyCategory (curry (snd K Y))).ReflectsIsomorphisms := by
    rw [hmap]
    infer_instance
  exact reflectsIsomorphisms_of_comp _ (mapHomotopyCategory (curry (snd K Y)))

end SSet

open SSet in
/-- Conservativity on the homotopy categories of nerves recovers the ordinary reflection of
isomorphisms. -/
theorem CategoryTheory.nerve.reflectsIsomorphisms_mapHomotopyCategory_nerveMap_iff
    {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    (mapHomotopyCategory (nerveMap F)).ReflectsIsomorphisms ↔ F.ReflectsIsomorphisms := by
  rw [reflectsIsomorphisms_mapHomotopyCategory_iff]
  have hmap {x y : C} (g : x ⟶ y) :
      ((nerve.edgeMk g).map (nerveMap F)).IsEquivalence ↔ IsIso (F.map g) := by
    rw [← nerve.isEquivalence_edgeMk_iff]
    exact Edge.isEquivalence_iff_of_edge_eq <|
      (congrArg ((nerveMap F).app _) (nerve.edgeMk_edge g)).trans
        ((nerveMap_app_mk₁ F g).trans (nerve.edgeMk_edge (F.map g)).symm)
  constructor
  · intro h
    exact ⟨fun g hg ↦ (nerve.isEquivalence_edgeMk_iff g).1
      (h _ ((hmap g).2 hg))⟩
  · intro h x y e he
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact (nerve.isEquivalence_edgeMk_iff g).2 ((isIso_iff_of_reflects_iso g F).1
      ((hmap g).1 he))
