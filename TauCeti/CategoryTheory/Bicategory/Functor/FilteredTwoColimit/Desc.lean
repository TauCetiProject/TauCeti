/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Cocone
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The universal property of the 2-colimit of a filtered diagram of categories

Let `F` be a pseudofunctor from a filtered category `J` to `Cat`. A pseudo-cocone on `F` with values
in a category `D` consists of functors `G j : F j ⥤ D` and of coherent isomorphisms
`F a ⋙ G j ≅ G i` for `a : i ⟶ j`. This file constructs the induced functor `desc` from the
2-colimit `FilteredTwoColimit F` to `D`, proves that it is unique up to isomorphism, and
characterizes when it is faithful, full, essentially surjective, and an equivalence. The criteria
are the statements on descent to a finite stage.

## Main definitions

* `CategoryTheory.Pseudofunctor.ιCocone`: the canonical pseudo-cocone.

* `TauCeti.CategoryTheory.FilteredTwoColimit.desc`: the induced functor.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompDescIso`: the isomorphism
  `ι j ⋙ desc c ≅ c.app j`.
* `TauCeti.CategoryTheory.FilteredTwoColimit.descUniqueIso`: a functor that restricts to the
  pseudo-cocone is isomorphic to `desc c`.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.faithful_desc_iff`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.full_desc_iff`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.essSurj_desc_iff`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_desc_iff`: the criteria.
* `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_desc_of_cofinal`: `desc` is an
  equivalence if the functors of the pseudo-cocone are faithful on a cofinal collection of stages
  and full on a possibly different one, and every object of the target is isomorphic to a value on
  some stage.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe w' w v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory TauCeti.CategoryTheory.FilteredTwoColimit

variable {J : Type u} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
  [IsFilteredOrEmpty J]

/-- The canonical pseudo-cocone of stage inclusions into the filtered 2-colimit. -/
@[expose, implicit_reducible]
noncomputable def ιCocone :
    Cocone F (TauCeti.CategoryTheory.FilteredTwoColimit F) where
  app := ι F
  iso a := ιCompIso a
  iso_comp_hom_app a b ab h X := ιCompIso_comp_hom_app a b ab h X

/-- The legs of the canonical pseudo-cocone are the stage inclusions. -/
@[simp]
theorem ιCocone_app (i : J) : (ιCocone F).app i = ι F i := (rfl)

/-- Its transition isomorphisms are the canonical comparisons of stage inclusions. -/
@[simp]
theorem ιCocone_iso {i j : J} (a : i ⟶ j) :
    (ιCocone F).iso a = ιCompIso (F := F) a := (rfl)

/-- Fullness of a stage inclusion gives fullness of the corresponding canonical leg. -/
instance full_ιCocone_app (i : J) [(ι F i).Full] : ((ιCocone F).app i).Full :=
  ‹(ι F i).Full›

/-- Faithfulness of a stage inclusion gives faithfulness of the corresponding canonical leg. -/
instance faithful_ιCocone_app (i : J) [(ι F i).Faithful] : ((ιCocone F).app i).Faithful :=
  ‹(ι F i).Faithful›

end CategoryTheory.Pseudofunctor

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
  (D : Type w) [Category.{w'} D]

variable {F D} (c : Cocone F D)

variable [IsFilteredOrEmpty J]

/-- The functor from the 2-colimit induced by a pseudo-cocone. It is exposed because the types of
its values on morphisms mention its values on objects. -/
@[expose, implicit_reducible, simps obj]
noncomputable def desc : FilteredTwoColimit F ⥤ D where
  obj X := (c.app X.stage).obj X.obj
  map {X Y} := liftHom (fun k a b φ ↦
    (c.iso a).inv.app X.obj ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y.obj)
    fun _ _ _ _ φ d ad bd ha hb ↦ c.map_pushHom φ d ad bd ha hb
  map_id X := by
    rw [← homMk_id (𝟙 X.stage), liftHom_homMk, CategoryTheory.Functor.map_id]
    exact (congrArg _ (Category.id_comp _)).trans ((c.iso (𝟙 X.stage)).inv_hom_id_app X.obj)
  map_comp f g := by
    obtain ⟨k, a, b, d, φ, ψ, rfl, rfl⟩ := exists_homMk_comp f g
    simp

/-- The value of the induced functor on a morphism given at a stage. -/
@[simp]
theorem desc_map_homMk {X Y : FilteredTwoColimit F} {k : J} (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    (desc c).map (homMk a b φ) =
      (c.iso a).inv.app X.obj ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y.obj :=
  liftHom_homMk _ _ a b φ

/-- The induced functor sends the image of a morphism `f` of a stage to the value on `f`. -/
@[simp]
theorem desc_map_ι_map {j : J} {X Y : F.obj (.mk j)} (f : X ⟶ Y) :
    (desc c).map ((ι F j).map f) = (c.app j).map f := by
  rw [ι_map_eq_homMk f (𝟙 j), desc_map_homMk]
  exact NatIso.naturality_1 (c.iso (𝟙 j)) f

/-- The induced functor restricts to the functor of the pseudo-cocone on each stage. -/
noncomputable def ιCompDescIso (j : J) : ι F j ⋙ desc c ≅ c.app j :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact desc_map_ι_map c f

/-- The component of `ιCompDescIso` at an object is the identity. -/
@[simp]
theorem ιCompDescIso_hom_app (j : J) (X : F.obj (.mk j)) :
    (ιCompDescIso c j).hom.app X = 𝟙 ((c.app j).obj X) :=
  (rfl)

/-- The inverse components of `ιCompDescIso`. -/
@[simp]
theorem ιCompDescIso_inv_app (j : J) (X : F.obj (.mk j)) :
    (ιCompDescIso c j).inv.app X = 𝟙 ((c.app j).obj X) :=
  (rfl)

/-- The induced functor sends the isomorphisms `ιCompIso` to those of the pseudo-cocone. -/
@[simp]
theorem desc_map_ιCompIso_hom_app {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)) :
    (desc c).map ((ιCompIso a).hom.app X) = (c.iso a).hom.app X := by
  rw [ιCompIso_hom_app, desc_map_homMk]
  refine (Iso.inv_comp_eq ((c.iso (𝟙 j)).app ((F.map a.toLoc).toFunctor.obj X))).2 ?_
  refine (Iso.inv_comp_eq ((c.app j).mapIso (F.compIso a (𝟙 j) a (Category.comp_id a) X))).2 ?_
  exact c.iso_comp_hom_app a (𝟙 j) a (Category.comp_id a) X

/-- The induced functor preserves the inverse comparison maps. -/
@[simp]
theorem desc_map_ιCompIso_inv_app {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)) :
    (desc c).map ((ιCompIso a).inv.app X) = (c.iso a).inv.app X := by
  have h : (desc c).mapIso ((ιCompIso a).app X) = (c.iso a).app X :=
    Iso.ext (desc_map_ιCompIso_hom_app c a X)
  exact congrArg Iso.inv h

/-- **Uniqueness of the induced functor.** A functor on the 2-colimit that restricts to the functors
of a pseudo-cocone, compatibly with the comparison isomorphisms, is isomorphic to the induced
functor. By `TauCeti.CategoryTheory.FilteredTwoColimit.natTrans_ext` the isomorphism is the only one
with the components `TauCeti.CategoryTheory.FilteredTwoColimit.descUniqueIso_hom_app`. -/
noncomputable def descUniqueIso (H : FilteredTwoColimit F ⥤ D) (α : ∀ j, ι F j ⋙ H ≅ c.app j)
    (hα : ∀ ⦃i j : J⦄ (a : i ⟶ j) (X : F.obj (.mk i)),
      H.map ((ιCompIso a).hom.app X) ≫ (α i).hom.app X =
        (α j).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (c.iso a).hom.app X) : H ≅ desc c :=
  NatIso.ofComponents (fun X ↦ (α X.stage).app X.obj) fun {X Y} f ↦ by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    have ha := CommSq.horiz_inv (f := H.mapIso ((ιCompIso a).app X.obj))
      (i := (c.iso a).app X.obj) (CommSq.mk (hα a X.obj))
    have hφ : H.map ((ι F k).map φ) ≫ (α k).hom.app _ = (α k).hom.app _ ≫ (c.app k).map φ :=
      (α k).hom.naturality φ
    rw [desc_map_homMk, homMk_eq_ιCompIso_comp, H.map_comp, H.map_comp]
    exact (ha.horiz_comp ((CommSq.mk hφ).horiz_comp (CommSq.mk (hα b Y.obj)))).w

/-- The components of `descUniqueIso`. -/
@[simp]
theorem descUniqueIso_hom_app (H : FilteredTwoColimit F ⥤ D) (α : ∀ j, ι F j ⋙ H ≅ c.app j)
    (hα : ∀ ⦃i j : J⦄ (a : i ⟶ j) (X : F.obj (.mk i)),
      H.map ((ιCompIso a).hom.app X) ≫ (α i).hom.app X =
        (α j).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (c.iso a).hom.app X) {j : J}
    (X : F.obj (.mk j)) :
    (descUniqueIso c H α hα).hom.app ((ι F j).obj X) = (α j).hom.app X :=
  (rfl)

/-- The inverse components of `descUniqueIso`. -/
@[simp]
theorem descUniqueIso_inv_app (H : FilteredTwoColimit F ⥤ D) (α : ∀ j, ι F j ⋙ H ≅ c.app j)
    (hα : ∀ ⦃i j : J⦄ (a : i ⟶ j) (X : F.obj (.mk i)),
      H.map ((ιCompIso a).hom.app X) ≫ (α i).hom.app X =
        (α j).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (c.iso a).hom.app X) {j : J}
    (X : F.obj (.mk j)) :
    (descUniqueIso c H α hα).inv.app ((ι F j).obj X) = (α j).inv.app X :=
  (rfl)

/-- The induced functor is faithful exactly when two morphisms of a stage with the same value agree
at a later stage. -/
theorem faithful_desc_iff :
    (desc c).Faithful ↔ ∀ ⦃k : J⦄ ⦃X Y : F.obj (.mk k)⦄ (f g : X ⟶ Y),
      (c.app k).map f = (c.app k).map g →
        ∃ (l : J) (a : k ⟶ l),
          (F.map a.toLoc).toFunctor.map f = (F.map a.toLoc).toFunctor.map g := by
  constructor
  · intro _ k X Y f g h
    exact ι_map_eq_ι_map_iff.1 ((desc c).map_injective (by rw [desc_map_ι_map, desc_map_ι_map, h]))
  · refine fun h ↦ ⟨fun {X Y} f g hfg ↦ ?_⟩
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
    rw [desc_map_homMk, desc_map_homMk, cancel_epi, cancel_mono] at hfg
    rw [homMk_eq_ιCompIso_comp, homMk_eq_ιCompIso_comp, ι_map_eq_ι_map_iff.2 (h φ ψ hfg)]

/-- The induced functor is faithful if each stage has a transition to a stage on which the functor
of the pseudo-cocone is faithful. -/
theorem faithful_desc_of_cofinal (h : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ (c.app j).Faithful) :
    (desc c).Faithful :=
  (faithful_desc_iff c).2 fun k _ _ f g hfg ↦ by
    obtain ⟨l, ⟨a⟩, hl⟩ := h k
    exact ⟨l, a, hl.map_injective
      ((Functor.map_eq_map_iff_of_iso (c.iso a) (f := f) (g := g)).mpr hfg)⟩

/-- The induced functor is faithful if the functors of the pseudo-cocone are. -/
theorem faithful_desc (h : ∀ j, (c.app j).Faithful) : (desc c).Faithful :=
  faithful_desc_of_cofinal c fun j ↦ ⟨j, ⟨𝟙 j⟩, h j⟩

/-- The induced functor is full exactly when every morphism between values of the pseudo-cocone
comes from a later stage. -/
theorem full_desc_iff :
    (desc c).Full ↔ ∀ ⦃i j : J⦄ (X : F.obj (.mk i)) (Y : F.obj (.mk j))
      (g : (c.app i).obj X ⟶ (c.app j).obj Y),
      ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
        (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y),
        (c.iso a).inv.app X ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y = g := by
  constructor
  · intro _ i j X Y g
    obtain ⟨f, hf⟩ := (desc c).map_surjective (X := (ι F i).obj X) (Y := (ι F j).obj Y) g
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    exact ⟨k, a, b, φ, (desc_map_homMk c a b φ).symm.trans hf⟩
  · refine fun h ↦ ⟨fun {X Y} g ↦ ?_⟩
    obtain ⟨k, a, b, φ, hφ⟩ := h X.obj Y.obj g
    exact ⟨homMk a b φ, (desc_map_homMk c a b φ).trans hφ⟩

/-- The induced functor is full if each stage has a transition to a stage on which the functor of
the pseudo-cocone is full. -/
theorem full_desc_of_cofinal (h : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ (c.app j).Full) : (desc c).Full :=
  (full_desc_iff c).2 fun i j X Y g ↦ by
    obtain ⟨k, a, b, hk⟩ : ∃ (k : J) (_ : i ⟶ k) (_ : j ⟶ k), (c.app k).Full := by
      obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs i j
      obtain ⟨l, ⟨d⟩, hl⟩ := h k
      exact ⟨l, a ≫ d, b ≫ d, hl⟩
    obtain ⟨φ, hφ⟩ := hk.map_surjective ((c.iso a).hom.app X ≫ g ≫ (c.iso b).inv.app Y)
    exact ⟨k, a, b, φ, by simp [hφ]⟩

/-- The induced functor is full if the functors of the pseudo-cocone are. -/
theorem full_desc (h : ∀ j, (c.app j).Full) : (desc c).Full :=
  full_desc_of_cofinal c fun j ↦ ⟨j, ⟨𝟙 j⟩, h j⟩

/-- The induced functor is essentially surjective exactly when every object comes from a stage. -/
theorem essSurj_desc_iff :
    (desc c).EssSurj ↔ ∀ d : D, ∃ (j : J) (X : F.obj (.mk j)), Nonempty ((c.app j).obj X ≅ d) := by
  constructor
  · exact fun _ d ↦ ⟨_, _, ⟨(desc c).objObjPreimageIso d⟩⟩
  · refine fun h ↦ ⟨fun d ↦ ?_⟩
    obtain ⟨j, X, e⟩ := h d
    exact ⟨(ι F j).obj X, e⟩

/-- The induced functor is an equivalence exactly when morphisms between values of the
pseudo-cocone descend to a later stage, uniquely up to a still later stage, and every object comes
from a stage. -/
theorem isEquivalence_desc_iff :
    (desc c).IsEquivalence ↔
      (∀ ⦃k : J⦄ ⦃X Y : F.obj (.mk k)⦄ (f g : X ⟶ Y), (c.app k).map f = (c.app k).map g →
        ∃ (l : J) (a : k ⟶ l),
          (F.map a.toLoc).toFunctor.map f = (F.map a.toLoc).toFunctor.map g) ∧
      (∀ ⦃i j : J⦄ (X : F.obj (.mk i)) (Y : F.obj (.mk j))
        (g : (c.app i).obj X ⟶ (c.app j).obj Y),
        ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
          (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y),
          (c.iso a).inv.app X ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y = g) ∧
      ∀ d : D, ∃ (j : J) (X : F.obj (.mk j)), Nonempty ((c.app j).obj X ≅ d) := by
  rw [← faithful_desc_iff, ← full_desc_iff, ← essSurj_desc_iff]
  exact ⟨fun h ↦ ⟨h.faithful, h.full, h.essSurj⟩,
    fun ⟨hf, hF, he⟩ ↦ { faithful := hf, full := hF, essSurj := he }⟩

/-- The induced functor is an equivalence if each stage has a transition to a stage with a faithful
functor and one to a stage with a full functor, and every object of the target is isomorphic to a
value on a stage. -/
theorem isEquivalence_desc_of_cofinal (hf : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ (c.app j).Faithful)
    (hF : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ (c.app j).Full)
    (he : ∀ d : D, ∃ (j : J) (X : F.obj (.mk j)), Nonempty ((c.app j).obj X ≅ d)) :
    (desc c).IsEquivalence where
  faithful := faithful_desc_of_cofinal c hf
  full := full_desc_of_cofinal c hF
  essSurj := (essSurj_desc_iff c).2 he

end TauCeti.CategoryTheory.FilteredTwoColimit
