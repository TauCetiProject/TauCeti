/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Functoriality of the 2-colimit of a filtered diagram of categories

Let `F` and `G` be pseudofunctors from a filtered category `J` to `Cat`. A strong transformation
`σ : F ⟶ G` induces a functor `map σ` between the 2-colimits. It is faithful, full, essentially
surjective or an equivalence if all components of `σ` are.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.map`: the functor induced by a strong transformation.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompMapIso`: its restriction to a stage.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_map`: a strong transformation whose
  components are equivalences induces an equivalence.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F G : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} (σ : StrongTrans F G)

/-- The comparison isomorphism of the pseudo-cocone `mapCocone`. -/
@[expose, simps! hom_app inv_app]
noncomputable def mapCoconeIso {i j : J} (a : i ⟶ j) :
    (F.map a.toLoc).toFunctor ⋙ (σ.app (.mk j)).toFunctor ⋙ ι G j ≅
      (σ.app (.mk i)).toFunctor ⋙ ι G i :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Cat.Hom.toNatIso (σ.naturality a.toLoc)) (ι G j) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (σ.app (.mk i)).toFunctor (ιCompIso a)

/-- The pseudo-cocone on `F` with values in the 2-colimit of `G` that a strong transformation from
`F` to `G` induces. -/
@[expose, simps]
noncomputable def mapCocone : Cocone F (FilteredTwoColimit G) where
  app j := (σ.app (.mk j)).toFunctor ⋙ ι G j
  iso a := mapCoconeIso σ a
  iso_comp_hom_app {i j k} a b ab h X := by
    have h₁ := congrArg (ι G k).map
      (σ.naturalityObjIso_hom_comp' a.toLoc b.toLoc ab.toLoc (by aesop) X)
    have h₂ := (ιCompIso (F := G) b).hom.naturality (σ.naturalityObjIso a.toLoc X).hom
    have h₃ := ιCompIso_comp_hom_app (F := G) a b ab h ((σ.app (.mk i)).toFunctor.obj X)
    have h₄ : (ι G k).map (G.compIso a b ab h ((σ.app (.mk i)).toFunctor.obj X)).inv ≫
          (ι G k).map (G.compIso a b ab h ((σ.app (.mk i)).toFunctor.obj X)).hom = 𝟙 _ :=
      ((ι G k).mapIso (G.compIso a b ab h ((σ.app (.mk i)).toFunctor.obj X))).inv_hom_id
    rw [← F.compIso_hom a b ab h, ← G.compIso_inv a b ab h, Functor.map_comp,
      Functor.map_comp, Functor.map_comp] at h₁
    simp only [Functor.comp_map] at h₂
    simp only [mapCoconeIso_hom_app, Functor.comp_map, ← σ.naturalityObjIso_hom]
    refine (congrArg₂ (· ≫ ·) h₁ h₃).trans ?_
    simp only [Category.assoc]
    rw [reassoc_of% h₄, reassoc_of% h₂]

/-- The functor between the 2-colimits induced by a strong transformation. -/
@[expose] noncomputable def map : FilteredTwoColimit F ⥤ FilteredTwoColimit G :=
  desc (mapCocone σ)

/-- The induced functor on an object from a stage. -/
@[simp]
theorem map_obj (X : FilteredTwoColimit F) :
    (map σ).obj X = (ι G X.stage).obj ((σ.app (.mk X.stage)).toFunctor.obj X.obj) :=
  rfl

/-- The induced functor on a morphism represented at a stage. -/
@[simp]
theorem map_map_homMk {X Y : FilteredTwoColimit F} {k : J}
    (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    (map σ).map (homMk a b φ) =
      ((mapCocone σ).iso a).inv.app X.obj ≫
        ((mapCocone σ).app k).map φ ≫ ((mapCocone σ).iso b).hom.app Y.obj :=
  desc_map_homMk (mapCocone σ) a b φ

/-- The induced functor on a morphism from a single stage. -/
@[simp]
theorem map_map_ι_map {j : J} {X Y : F.obj (.mk j)} (f : X ⟶ Y) :
    (map σ).map ((ι F j).map f) =
      ((σ.app (.mk j)).toFunctor ⋙ ι G j).map f :=
  desc_map_ι_map (mapCocone σ) f

/-- The induced functor sends a stage comparison to the naturality map followed by the
comparison in the target diagram. -/
@[simp]
theorem map_map_ιCompIso_hom_app {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)) :
    (map σ).map ((ιCompIso a).hom.app X) =
      (ι G j).map ((σ.naturality a.toLoc).hom.toNatTrans.app X) ≫
        (ιCompIso a).hom.app ((σ.app (.mk i)).toFunctor.obj X) :=
  (desc_map_ιCompIso_hom_app (mapCocone σ) a X).trans (mapCoconeIso_hom_app σ a X)

/-- The induced functor sends an inverse stage comparison to the inverse comparison
followed by the inverse naturality map. -/
@[simp]
theorem map_map_ιCompIso_inv_app {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)) :
    (map σ).map ((ιCompIso a).inv.app X) =
      (ιCompIso a).inv.app ((σ.app (.mk i)).toFunctor.obj X) ≫
        (ι G j).map ((σ.naturality a.toLoc).inv.toNatTrans.app X) :=
  (desc_map_ιCompIso_inv_app (mapCocone σ) a X).trans (mapCoconeIso_inv_app σ a X)

/-- The induced functor between the 2-colimits restricts to the components of the strong
transformation. -/
@[expose]
noncomputable def ιCompMapIso (j : J) : ι F j ⋙ map σ ≅ (σ.app (.mk j)).toFunctor ⋙ ι G j :=
  ιCompDescIso (mapCocone σ) j

/-- The component of the stage comparison is the identity. -/
@[simp]
theorem ιCompMapIso_hom_app (j : J) (X : F.obj (.mk j)) :
    (ιCompMapIso σ j).hom.app X = 𝟙 _ :=
  ιCompDescIso_hom_app (mapCocone σ) j X

/-- The inverse component of the stage comparison is the identity. -/
@[simp]
theorem ιCompMapIso_inv_app (j : J) (X : F.obj (.mk j)) :
    (ιCompMapIso σ j).inv.app X = 𝟙 _ :=
  ιCompDescIso_inv_app (mapCocone σ) j X

/-- The induced functor is faithful if the components are. -/
theorem faithful_map (h : ∀ j, (σ.app (.mk j)).toFunctor.Faithful) : (map σ).Faithful := by
  refine (faithful_desc_iff _).2 fun k X Y f g hfg ↦ ?_
  obtain ⟨l, a, ha⟩ := ι_map_eq_ι_map_iff.1 hfg
  refine ⟨l, a, (h l).map_injective ?_⟩
  rw [← cancel_mono (σ.naturalityObjIso a.toLoc Y).hom, σ.naturalityObjIso_hom_naturality,
    σ.naturalityObjIso_hom_naturality, ha]

/-- The induced functor is full if the components are. -/
theorem full_map (h : ∀ j, (σ.app (.mk j)).toFunctor.Full) : (map σ).Full := by
  refine (full_desc_iff _).2 fun i j X Y g ↦ ?_
  obtain ⟨k, a, b, ψ, rfl⟩ : ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
      (ψ : (G.map a.toLoc).toFunctor.obj ((σ.app (.mk i)).toFunctor.obj X) ⟶
        (G.map b.toLoc).toFunctor.obj ((σ.app (.mk j)).toFunctor.obj Y)),
      homMk (X := (ι G i).obj _) (Y := (ι G j).obj _) a b ψ = g := exists_homMk g
  obtain ⟨φ, hφ⟩ := (h k).map_surjective
    ((σ.naturalityObjIso a.toLoc X).hom ≫ ψ ≫ (σ.naturalityObjIso b.toLoc Y).inv)
  have h₁ : (ι G k).map (σ.naturalityObjIso a.toLoc X).inv ≫
      (ι G k).map ((σ.app (.mk k)).toFunctor.map φ) ≫
        (ι G k).map (σ.naturalityObjIso b.toLoc Y).hom = (ι G k).map ψ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (ι G k).map (by rw [hφ]; simp)
  refine ⟨k, a, b, φ, Eq.trans ?_ (homMk_eq_ιCompIso_comp (X := (ι G i).obj _)
    (Y := (ι G j).obj _) a b ψ).symm⟩
  simp only [mapCocone_iso, mapCoconeIso_inv_app, mapCoconeIso_hom_app,
    ← σ.naturalityObjIso_inv, ← σ.naturalityObjIso_hom]
  -- Expose the composite functor under the dependent endpoints of the cocone maps.
  change ((ιCompIso (F := G) a).inv.app ((σ.app (.mk i)).toFunctor.obj X) ≫
      (ι G k).map (σ.naturalityObjIso a.toLoc X).inv) ≫
    (ι G k).map ((σ.app (.mk k)).toFunctor.map φ) ≫
    (ι G k).map (σ.naturalityObjIso b.toLoc Y).hom ≫
    (ιCompIso b).hom.app ((σ.app (.mk j)).toFunctor.obj Y) = _
  rw [Category.assoc, reassoc_of% h₁]
  rfl

/-- The induced functor is essentially surjective if the components are. -/
theorem essSurj_map (h : ∀ j, (σ.app (.mk j)).toFunctor.EssSurj) : (map σ).EssSurj :=
  (essSurj_desc_iff _).2 fun Y ↦ by
    obtain ⟨X, ⟨e⟩⟩ := (h Y.stage).mem_essImage Y.obj
    exact ⟨Y.stage, X, ⟨(ι G Y.stage).mapIso e⟩⟩

/-- The induced functor is an equivalence if the components are. -/
theorem isEquivalence_map (h : ∀ j, (σ.app (.mk j)).toFunctor.IsEquivalence) :
    (map σ).IsEquivalence where
  faithful := faithful_map σ fun j ↦ (h j).faithful
  full := full_map σ fun j ↦ (h j).full
  essSurj := essSurj_map σ fun j ↦ (h j).essSurj

end TauCeti.CategoryTheory.FilteredTwoColimit
