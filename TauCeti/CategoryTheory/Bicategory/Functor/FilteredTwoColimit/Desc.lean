/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit

/-!
# The universal property of the 2-colimit of a filtered diagram of categories

Let `F` be a pseudofunctor from a filtered category `J` to `Cat`. A pseudo-cocone on `F` with values
in a category `D` consists of functors `G j : F j ⥤ D` and of coherent isomorphisms
`F a ⋙ G j ≅ G i` for `a : i ⟶ j`. This file constructs the induced functor `desc` from the
2-colimit `FilteredTwoColimit F` to `D`, proves that it is unique up to isomorphism, and
characterizes when it is faithful, full, essentially surjective, and an equivalence. The criteria
are the statements on descent to a finite stage.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.Cocone`: pseudo-cocones on `F`.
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

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe w' w v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
  (D : Type w) [Category.{w'} D]

/-- A pseudo-cocone on `F` with values in a category `D` of arbitrary size: functors `F j ⥤ D` and
isomorphisms `F a ⋙ app j ≅ app i` for `a : i ⟶ j` that are compatible with composition. The
compatibility with identities follows
(`TauCeti.CategoryTheory.FilteredTwoColimit.Cocone.iso_id_hom_app`). -/
structure Cocone where
  /-- The functor on the stage `j`. -/
  app (j : J) : F.obj (.mk j) ⥤ D
  /-- The comparison isomorphism for an arrow of stages. -/
  iso {i j : J} (a : i ⟶ j) : (F.map a.toLoc).toFunctor ⋙ app j ≅ app i
  /-- The comparison isomorphism of a composite. -/
  iso_comp_hom_app {i j k : J} (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (iso ab).hom.app X =
      (app k).map (F.compIso a b ab h X).hom ≫
        (iso b).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (iso a).hom.app X

variable {F D} (c : Cocone F D)

namespace Cocone

variable {i j k l : J}

/-- The inverse of the comparison isomorphism of a composite. -/
theorem iso_comp_inv_app (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (c.iso ab).inv.app X =
      (c.iso a).inv.app X ≫ (c.iso b).inv.app ((F.map a.toLoc).toFunctor.obj X) ≫
        (c.app k).map (F.compIso a b ab h X).inv := by
  rw [← cancel_epi ((c.iso ab).hom.app X), Iso.hom_inv_id_app, c.iso_comp_hom_app a b ab h]
  simp [← Functor.map_comp]

/-- The value of a pseudo-cocone on the transport of a morphism to a later stage. -/
theorem map_pushHom {X : F.obj (.mk i)} {Y : F.obj (.mk j)} {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (d : k ⟶ l) (ad : i ⟶ l) (bd : j ⟶ l) (ha : a ≫ d = ad) (hb : b ≫ d = bd) :
    (c.iso ad).inv.app X ≫ (c.app l).map (pushHom φ d ad bd ha hb) ≫ (c.iso bd).hom.app Y =
      (c.iso a).inv.app X ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y := by
  have h : (c.iso d).inv.app ((F.map a.toLoc).toFunctor.obj X) ≫
      (c.app l).map ((F.map d.toLoc).toFunctor.map φ) ≫
        (c.iso d).hom.app ((F.map b.toLoc).toFunctor.obj Y) = (c.app k).map φ :=
    NatIso.naturality_1 (c.iso d) φ
  rw [c.iso_comp_inv_app a d ad ha, c.iso_comp_hom_app b d bd hb, ← h]
  simp [pushHom_eq]

/-- The comparison isomorphism of an identity is given by the coherence isomorphism of `F`. -/
theorem iso_id_hom_app (X : F.obj (.mk i)) :
    (c.iso (𝟙 i)).hom.app X = (c.app i).map (F.idIso X).hom := by
  have h := c.iso_comp_hom_app (𝟙 i) (𝟙 i) (𝟙 i) (Category.comp_id _) X
  have h₁ : (c.app i).map ((F.map (𝟙 i).toLoc).toFunctor.map (F.idIso X).hom) ≫
      (c.iso (𝟙 i)).hom.app X = (c.iso (𝟙 i)).hom.app _ ≫ (c.app i).map (F.idIso X).hom :=
    (c.iso (𝟙 i)).hom.naturality (F.idIso X).hom
  rw [F.compIso_id_comp_hom (𝟙 i) (Category.comp_id _)] at h
  rw [← cancel_epi ((c.iso (𝟙 i)).hom.app ((F.map (𝟙 i).toLoc).toFunctor.obj X)), ← h₁]
  exact ((Iso.eq_inv_comp ((c.app i).mapIso
    ((F.map (𝟙 i).toLoc).toFunctor.mapIso (F.idIso X)))).1 h).symm

end Cocone

variable [IsFilteredOrEmpty J]

section Hom

variable {X Y Z : FilteredTwoColimit F} {k : J}

/-- A pair of morphisms of the 2-colimit is given by a pair of morphisms at one stage. -/
theorem exists_homMk₂ (f g : X ⟶ Y) :
    ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj),
      homMk a b φ = f ∧ homMk a b ψ = g := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
  obtain ⟨l, a', b', ψ, rfl⟩ := exists_homMk g
  obtain ⟨m, c, d, ha, hb⟩ := IsFiltered.bowtie a a' b b'
  exact ⟨m, a ≫ c, b ≫ c, pushHom φ c _ _ rfl rfl, pushHom ψ d _ _ ha.symm hb.symm,
    homMk_pushHom φ c _ _ rfl rfl, homMk_pushHom ψ d _ _ ha.symm hb.symm⟩

/-- Two composable morphisms of the 2-colimit are given by composable morphisms at one stage. -/
theorem exists_homMk_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k) (c : Z.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
      (ψ : (F.map b.toLoc).toFunctor.obj Y.obj ⟶ (F.map c.toLoc).toFunctor.obj Z.obj),
      homMk a b φ = f ∧ homMk b c ψ = g := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
  obtain ⟨l, b', c, ψ, rfl⟩ := exists_homMk g
  obtain ⟨m, d, e, h⟩ := IsFiltered.span b b'
  exact ⟨m, a ≫ d, b ≫ d, c ≫ e, pushHom φ d _ _ rfl rfl, pushHom ψ e _ _ h.symm rfl,
    homMk_pushHom φ d _ _ rfl rfl, homMk_pushHom ψ e _ _ h.symm rfl⟩

/-- A morphism given by `φ` at a stage is the image of `φ`, composed with the isomorphisms between
the objects and their images at that stage. -/
theorem homMk_eq_ιCompIso_comp (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    homMk a b φ =
      (ιCompIso a).inv.app X.obj ≫ (ι F k).map φ ≫ (ιCompIso b).hom.app Y.obj := by
  rw [ιCompIso_hom_app, ιCompIso_inv_app, ι_map_eq_homMk φ (𝟙 k), homMk_comp_homMk,
    homMk_comp_homMk]
  exact congrArg (homMk a b) ((pushHom_id φ).symm.trans (pushHom_eq φ _ _ _ _ _))

end Hom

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
theorem desc_map_homMk {X Y : FilteredTwoColimit F} {k : J} (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    (desc c).map (homMk a b φ) =
      (c.iso a).inv.app X.obj ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y.obj :=
  liftHom_homMk _ _ a b φ

/-- The induced functor sends the image of a morphism `f` of a stage to the value on `f`. -/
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

/-- The induced functor sends the isomorphisms `ιCompIso` to those of the pseudo-cocone. -/
theorem desc_map_ιCompIso_hom_app {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)) :
    (desc c).map ((ιCompIso a).hom.app X) = (c.iso a).hom.app X := by
  rw [ιCompIso_hom_app, desc_map_homMk]
  refine (Iso.inv_comp_eq ((c.iso (𝟙 j)).app ((F.map a.toLoc).toFunctor.obj X))).2 ?_
  refine (Iso.inv_comp_eq ((c.app j).mapIso (F.compIso a (𝟙 j) a (Category.comp_id a) X))).2 ?_
  exact c.iso_comp_hom_app a (𝟙 j) a (Category.comp_id a) X

/-- Two natural transformations from a functor on the 2-colimit are equal if they agree on the
images of the stages. -/
theorem natTrans_ext {H K : FilteredTwoColimit F ⥤ D} {α β : H ⟶ K}
    (h : ∀ (j : J) (X : F.obj (.mk j)), α.app ((ι F j).obj X) = β.app ((ι F j).obj X)) : α = β :=
  NatTrans.ext (funext fun X ↦ h X.stage X.obj)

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
    have ha : H.map ((ιCompIso a).inv.app X.obj) ≫
        (α k).hom.app ((F.map a.toLoc).toFunctor.obj X.obj) =
          (α X.stage).hom.app X.obj ≫ (c.iso a).inv.app X.obj :=
      (Iso.inv_comp_eq (H.mapIso ((ιCompIso a).app X.obj))).2 <| by
        rw [← Category.assoc]
        exact (Iso.eq_comp_inv ((c.iso a).app X.obj)).2 (hα a X.obj).symm
    have hφ : H.map ((ι F k).map φ) ≫ (α k).hom.app _ = (α k).hom.app _ ≫ (c.app k).map φ :=
      (α k).hom.naturality φ
    rw [desc_map_homMk, homMk_eq_ιCompIso_comp, H.map_comp, H.map_comp]
    refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (hα b Y.obj))))).trans ?_
    rw [reassoc_of% hφ, reassoc_of% ha]
    rfl

/-- The components of `descUniqueIso`. -/
@[simp]
theorem descUniqueIso_hom_app (H : FilteredTwoColimit F ⥤ D) (α : ∀ j, ι F j ⋙ H ≅ c.app j)
    (hα : ∀ ⦃i j : J⦄ (a : i ⟶ j) (X : F.obj (.mk i)),
      H.map ((ιCompIso a).hom.app X) ≫ (α i).hom.app X =
        (α j).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (c.iso a).hom.app X) {j : J}
    (X : F.obj (.mk j)) :
    (descUniqueIso c H α hα).hom.app ((ι F j).obj X) = (α j).hom.app X :=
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

/-- The induced functor is faithful if the functors of the pseudo-cocone are. -/
theorem faithful_desc (h : ∀ j, (c.app j).Faithful) : (desc c).Faithful :=
  (faithful_desc_iff c).2 fun k _ _ _ _ hfg ↦ ⟨k, 𝟙 k, by rw [(h k).map_injective hfg]⟩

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

/-- The induced functor is full if the functors of the pseudo-cocone are. -/
theorem full_desc (h : ∀ j, (c.app j).Full) : (desc c).Full :=
  (full_desc_iff c).2 fun i j X Y g ↦ by
    obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs i j
    obtain ⟨φ, hφ⟩ := (h k).map_surjective ((c.iso a).hom.app X ≫ g ≫ (c.iso b).inv.app Y)
    exact ⟨k, a, b, φ, by simp [hφ]⟩

/-- The induced functor is essentially surjective exactly when every object comes from a stage. -/
theorem essSurj_desc_iff :
    (desc c).EssSurj ↔ ∀ d : D, ∃ (j : J) (X : F.obj (.mk j)), Nonempty ((c.app j).obj X ≅ d) := by
  constructor
  · exact fun _ d ↦ ⟨_, _, ⟨(desc c).objObjPreimageIso d⟩⟩
  · refine fun h ↦ ⟨fun d ↦ ?_⟩
    obtain ⟨j, X, e⟩ := h d
    exact ⟨(ι F j).obj X, e⟩

/-- **The criterion for an equivalence.** The induced functor is an equivalence exactly when
morphisms between values of the pseudo-cocone come from a later stage, two morphisms of a stage with
the same value agree at a later stage, and every object comes from a stage. -/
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
  exact ⟨fun h ↦ ⟨h.faithful, h.full, h.essSurj⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

end TauCeti.CategoryTheory.FilteredTwoColimit
