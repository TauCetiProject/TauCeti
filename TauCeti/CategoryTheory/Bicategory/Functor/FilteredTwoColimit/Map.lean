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
surjective or an equivalence if all components of `σ` are. If all transition functors of `F` out of
a stage `j` are equivalences, the functor from the stage `j` to the 2-colimit is an equivalence. In
particular the 2-colimit of a constant diagram is the constant value.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.map`: the functor induced by a strong transformation.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompMapIso`: its restriction to a stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.equivConst`: the 2-colimit of a constant diagram.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_map`: a strong transformation whose
  components are equivalences induces an equivalence.
* `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_ι`: the 2-colimit of an eventually
  constant diagram.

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
  NatIso.ofComponents (fun X ↦ (ι G j).mapIso (σ.naturalityObjIso a.toLoc X) ≪≫
    (ιCompIso a).app ((σ.app (.mk i)).toFunctor.obj X)) fun {X Y} f ↦ by
      have h₁ := congrArg (ι G j).map (σ.naturalityObjIso_hom_naturality a.toLoc f)
      have h₂ := (ιCompIso (F := G) a).hom.naturality ((σ.app (.mk i)).toFunctor.map f)
      rw [Functor.map_comp, Functor.map_comp] at h₁
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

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
    have h₄ : (ι G k).map ((G.mapComp' a.toLoc b.toLoc ab.toLoc (by aesop)).inv.toNatTrans.app
        ((σ.app (.mk i)).toFunctor.obj X)) ≫
          (ι G k).map (G.compIso a b ab h ((σ.app (.mk i)).toFunctor.obj X)).hom = 𝟙 _ :=
      ((ι G k).mapIso (G.compIso a b ab h ((σ.app (.mk i)).toFunctor.obj X))).inv_hom_id
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₁
    refine (congrArg₂ (· ≫ ·) h₁ h₃).trans ?_
    simp only [Category.assoc]
    rw [reassoc_of% h₄]
    refine (congrArg (_ ≫ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (ιCompIso a).hom.app _) h₂).trans (Category.assoc _ _ _)))).trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

/-- The functor between the 2-colimits induced by a strong transformation. -/
noncomputable def map : FilteredTwoColimit F ⥤ FilteredTwoColimit G :=
  desc (mapCocone σ)

/-- The induced functor between the 2-colimits restricts to the components of the strong
transformation. -/
noncomputable def ιCompMapIso (j : J) : ι F j ⋙ map σ ≅ (σ.app (.mk j)).toFunctor ⋙ ι G j :=
  ιCompDescIso (mapCocone σ) j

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
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ (ιCompIso b).hom.app _) h₁)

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

/-- The functor from the stage `j` to the 2-colimit is an equivalence if all transition functors out
of `j` are. -/
theorem isEquivalence_ι (j : J)
    (h : ∀ ⦃k : J⦄ (a : j ⟶ k), (F.map a.toLoc).toFunctor.IsEquivalence) :
    (ι F j).IsEquivalence where
  faithful := faithful_ι fun _ a ↦ (h a).faithful
  full := full_ι fun _ a ↦ (h a).full
  essSurj := ⟨fun X ↦ by
    obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs X.stage j
    obtain ⟨Y, ⟨e⟩⟩ := (h b).essSurj.mem_essImage ((F.map a.toLoc).toFunctor.obj X.obj)
    exact ⟨Y, ⟨((ιCompIso b).app Y).symm ≪≫ (ι F k).mapIso e ≪≫ (ιCompIso a).app X.obj⟩⟩⟩

/-- The 2-colimit of the constant diagram with value `C` is equivalent to `C`. -/
noncomputable def equivConst (J : Type u) [Category.{v} J] [IsFiltered J] (C : Cat.{v', u'}) :
    FilteredTwoColimit ((Functor.const J).obj C).toPseudofunctor' ≌ C :=
  have := isEquivalence_ι (F := ((Functor.const J).obj C).toPseudofunctor')
    (IsFiltered.nonempty (C := J)).some fun _ _ ↦
      inferInstanceAs (𝟭 C).IsEquivalence
  (ι ((Functor.const J).obj C).toPseudofunctor'
    (IsFiltered.nonempty (C := J)).some).asEquivalence.symm

end TauCeti.CategoryTheory.FilteredTwoColimit
