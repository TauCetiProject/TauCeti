/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FunctorCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.CatEnriched

/-!
# Categorical equivalences of quasicategories

Mathlib's strict bicategory `SSet.QCat.bicategory` has quasicategories as objects, maps of
simplicial sets as `1`-morphisms, and as hom-categories the homotopy categories of the
simplicial internal homs `Fun(X, Y)`. A map `f : X ⟶ Y` of quasicategories is a *categorical
equivalence* when it is an equivalence in this bicategory: it has a quasi-inverse `g` together
with invertible natural transformations `𝟙 ≅ f ≫ g` and `g ≫ f ≅ 𝟙` in the homotopy categories
of `Fun(X, X)` and `Fun(Y, Y)`.

Equivalence of homotopy categories alone is weaker, since categorical equivalences also identify
the higher mapping spaces. The comparison in the other direction is supplied here: the homotopy
category functor acts on hom-categories through `SSet.ihomHoFunctor`, so every categorical
equivalence induces an equivalence of homotopy categories. For nerves of ordinary categories the
two notions agree with equivalence of categories.

A categorical equivalence is moreover fully faithful (`SSet.IsFullyFaithful`): it induces weak
equivalences of right mapping spaces. An invertible `2`-morphism `f ≅ g` is the class of an
equivalence of `Fun(X, Y)` (`SSet.QCat.exists_isEquivalence_of_iso`), so `f` and `g` induce weak
homotopy equivalences of right mapping spaces together
(`SSet.rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence`). For a quasi-inverse
`g` of `f`, the composites `f ≫ g` and `g ≫ f` are thus fully faithful, and two out of six gives
the full faithfulness of `f`.

## Main declarations

* `SSet.QCat.homotopyCategoryFunctor X Y`: the functor from the hom-category `X ⟶ Y` of the
  bicategory of quasicategories to `ho X ⥤ ho Y`, which sends `f` to `mapHomotopyCategory f.hom`.
* `SSet.QCat.nonempty_iso_homMk_pre_app`: an invertible `2`-morphism `h ≅ h'` gives an invertible
  `2`-morphism between the precomposition maps `Fun(Y, E) ⟶ Fun(X, E)`.
* `SSet.QCat.IsCategoricalEquivalence`: categorical equivalences of quasicategories, with
  `SSet.QCat.isCategoricalEquivalence_iff_exists_equivalence` identifying them with the
  `1`-morphisms underlying equivalences in the bicategory. They contain the isomorphisms, are
  closed under composition, are invariant under invertible `2`-morphisms and satisfy two out of
  three.
* `SSet.QCat.IsCategoricalEquivalence.iff_of_comm_iso`: in a commuting square whose vertical maps
  are isomorphisms, one horizontal map is a categorical equivalence exactly when the other is.
* `SSet.QCat.IsCategoricalEquivalence.pre_app`: precomposition `Fun(Y, E) ⟶ Fun(X, E)` with a
  categorical equivalence `X ⟶ Y` is a categorical equivalence.
* `SSet.QCat.IsCategoricalEquivalence.of_rlp_monomorphisms`: a trivial fibration between
  quasicategories is a categorical equivalence.
* `SSet.HomotopyCategory.exists_edge_isIso_homMk_of_rlp_monomorphisms`: vertices with the same image
  under a trivial fibration are joined by an edge which is invertible in the homotopy category and
  lies over a degenerate edge.
* `SSet.HomotopyCategory.nonempty_iso_mk_of_rlp_monomorphisms`: in particular they are isomorphic in
  the homotopy category.
* `SSet.QCat.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory`: a categorical
  equivalence induces an equivalence of homotopy categories.
* `SSet.QCat.IsCategoricalEquivalence.exists_isEquivalence`: a categorical equivalence is
  essentially surjective, every vertex of the target being joined by an equivalence to a vertex of
  the image.
* `SSet.QCat.IsCategoricalEquivalence.isEquivalence_map_iff`: a categorical equivalence preserves
  and reflects equivalences.
* `SSet.QCat.homEquiv_eq_mk`, `SSet.QCat.exists_isEquivalence_of_iso`: the objects of the
  hom-categories are the vertices of `Fun(X, Y)`, and their isomorphisms are classes of
  equivalences of `Fun(X, Y)`.
* `SSet.QCat.nonempty_iso_of_isEquivalence`: conversely, an equivalence of `Fun(X, Y)` between the
  vertices corresponding to `f` and `g` gives an invertible `2`-morphism `f ≅ g`.
* `SSet.QCat.isCategoricalEquivalence_of_isEquivalence_comp`: a map is a categorical equivalence
  when both composites with some map back are equivalent to the identities in the functor
  quasicategories.
* `SSet.QCat.IsCategoricalEquivalence.of_iso`,
  `SSet.QCat.IsCategoricalEquivalence.of_isEquivalence`: categorical equivalences are invariant
  under invertible `2`-morphisms, that is under equivalences of `Fun(X, Y)`.
* `SSet.QCat.isFullyFaithful_iff_of_iso`: isomorphic `1`-morphisms are fully faithful together.
* `SSet.QCat.IsCategoricalEquivalence.isFullyFaithful`: **a categorical equivalence is fully
  faithful.**
* `CategoryTheory.Iso.nerveMap`: a natural isomorphism of functors gives an invertible natural
  transformation between their nerves, with components computed by
  `CategoryTheory.Iso.nerveMap_hom_base` and `CategoryTheory.Iso.nerveMap_inv_base`.
* `SSet.QCat.isCategoricalEquivalence_homMk_nerveMap_iff`: a functor between categories is an
  equivalence exactly when its nerve is a categorical equivalence.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.10 and §2.4.6.
* J. Lurie, *Kerodon*, §4.5 (equivalences of ∞-categories) and §4.6.2 (fully faithful and
  essentially surjective functors).
* E. Riehl and D. Verity, *The 2-category theory of quasi-categories*, Adv. Math. 280 (2015).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.QCat

/-- The hom-categories of the bicategory of quasicategories, made available to instance
search on the type `X ⟶ Y` of maps of quasicategories. -/
instance homCategory (X Y : QCat.{u}) : Category (X ⟶ Y) := Bicategory.homCategory X Y

/-- The underlying simplicial set of an object of the category of quasicategories is a
quasicategory. -/
instance quasicategory_obj (X : QCat.{u}) : X.obj.Quasicategory :=
  X.property

variable {X Y Z : QCat.{u}}

/-- The functor from the hom-category `X ⟶ Y` of the bicategory of quasicategories to the
category of functors between the homotopy categories. It sends a map `f` to
`mapHomotopyCategory f.hom`, see `homotopyCategoryFunctor_obj`. -/
noncomputable def homotopyCategoryFunctor (X Y : QCat.{u}) :
    (X ⟶ Y) ⥤ (X.obj.HomotopyCategory ⥤ Y.obj.HomotopyCategory) where
  obj f := (ihomHoFunctor X.obj Y.obj).obj (CatEnrichedOrdinary.homEquiv f)
  map α := (ihomHoFunctor X.obj Y.obj).map α.base
  map_id _ := (ihomHoFunctor X.obj Y.obj).map_id _
  map_comp α β := (ihomHoFunctor X.obj Y.obj).map_comp α.base β.base

@[simp]
lemma homotopyCategoryFunctor_obj (f : X ⟶ Y) :
    (homotopyCategoryFunctor X Y).obj f = mapHomotopyCategory f.hom :=
  -- The vertex of `Fun(X, Y)` classified by `f` is `natTransEquiv.symm f.hom`, which
  -- uncurries to `f.hom` by definition.
  ihomHoFunctor_obj_mk _

/-- The value of `homotopyCategoryFunctor X Y` on `f` is the value of `ihomHoFunctor` on the
vertex of `Fun(X, Y)` corresponding to `f`. -/
lemma homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj (f : X ⟶ Y) :
    (homotopyCategoryFunctor X Y).obj f =
      (ihomHoFunctor X.obj Y.obj).obj (CatEnrichedOrdinary.homEquiv f) :=
  (rfl)

/-- On a `2`-morphism `α`, the functor `homotopyCategoryFunctor X Y` is `ihomHoFunctor` applied to
the underlying morphism of `ho Fun(X, Y)`; its components are computed on edges by
`ihomHoFunctor_map_homMk_app`. -/
@[simp]
lemma homotopyCategoryFunctor_map {f g : X ⟶ Y} (α : f ⟶ g) :
    (homotopyCategoryFunctor X Y).map α =
      eqToHom (homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f) ≫
        (ihomHoFunctor X.obj Y.obj).map α.base ≫
        eqToHom (homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj g).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The object of the hom-category `X ⟶ Y` underlying a `1`-morphism `f` of the bicategory of
quasicategories is the vertex of `Fun(X, Y)` corresponding to the map `f.hom`. -/
lemma homEquiv_eq_mk (f : X ⟶ Y) :
    CatEnrichedOrdinary.homEquiv f = HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) :=
  -- The `Cat`-enrichment is transported from the `SSet`-enrichment along `hoFunctor`, so by
  -- definition `homEquiv f` is the class of the vertex `unitHomEquiv _ (eHomEquiv SSet f)`, and
  -- `eHomEquiv SSet f` uncurries to `f.hom` by definition, as in `homotopyCategoryFunctor_obj`.
  congrArg HomotopyCategory.mk
    ((Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_unitHomEquiv (eHomEquiv SSet f)))

/-- An invertible `2`-morphism `f ≅ g` of the bicategory of quasicategories is the class of an
equivalence of `Fun(X, Y)` between the vertices corresponding to `f` and `g`. -/
lemma exists_isEquivalence_of_iso {f g : X ⟶ Y} (e : f ≅ g) :
    ∃ α : Edge ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ((ihomObj₀Equiv X.obj Y.obj).symm g.hom),
      α.IsEquivalence := by
  let φ : HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm g.hom) :=
    eqToIso (homEquiv_eq_mk f).symm ≪≫ CatEnrichedOrdinary.isoEquiv e ≪≫
      eqToIso (homEquiv_eq_mk g)
  exact HomotopyCategory.nonempty_iso_mk_iff.1 ⟨φ⟩

/-- An equivalence of `Fun(X, Y)` between the vertices corresponding to `f` and `g` gives an
invertible `2`-morphism `f ≅ g` of the bicategory of quasicategories. -/
lemma nonempty_iso_of_isEquivalence {f g : X ⟶ Y}
    {α : Edge ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ((ihomObj₀Equiv X.obj Y.obj).symm g.hom)}
    (hα : α.IsEquivalence) : Nonempty (f ≅ g) := by
  obtain ⟨φ⟩ := HomotopyCategory.nonempty_iso_mk_iff.2 ⟨α, hα⟩
  let ψ : CatEnrichedOrdinary.homEquiv f ≅ CatEnrichedOrdinary.homEquiv g :=
    eqToIso (homEquiv_eq_mk f) ≪≫ φ ≪≫ eqToIso (homEquiv_eq_mk g).symm
  exact ⟨CatEnrichedOrdinary.isoEquiv.symm ψ⟩

/-- Isomorphic `1`-morphisms of the bicategory of quasicategories induce weak homotopy
equivalences of right mapping spaces together. -/
private lemma isWeakHomotopyEquivalence_map_of_iso {f g : X ⟶ Y} (e : f ≅ g) (x y : X.obj _⦋0⦌)
    (hf : IsWeakHomotopyEquivalence (rightMappingSpace.map x y f.hom)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y g.hom) := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  have h := rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence hα x y
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.1 hf

/-- **Full faithfulness is invariant under isomorphism of `1`-morphisms**: if `f` and `g` are
isomorphic in the hom-category `X ⟶ Y` of the bicategory of quasicategories, then `f` is fully
faithful exactly when `g` is. -/
lemma isFullyFaithful_iff_of_iso {f g : X ⟶ Y} (e : f ≅ g) :
    IsFullyFaithful f.hom ↔ IsFullyFaithful g.hom := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  simpa only [Equiv.apply_symm_apply] using isFullyFaithful_iff_of_isEquivalence hα

/-- An invertible `2`-morphism `h ≅ h'` between maps `X ⟶ Y` of quasicategories gives an
invertible `2`-morphism between the precomposition maps `Fun(Y, E) ⟶ Fun(X, E)`: it is the image of
`h ≅ h'` under precomposition as a map `Fun(X, Y) ⟶ Fun(Fun(Y, E), Fun(X, E))`, which sends the
vertex of `k` to the vertex of `pre k` (`SSet.curry_braiding_comp_app_ihomObj₀Equiv_symm`). -/
lemma nonempty_iso_homMk_pre_app {h h' : X ⟶ Y} (α : h ≅ h') (E : SSet.{u}) [Quasicategory E] :
    Nonempty ((ObjectProperty.homMk ((pre h.hom).app E) :
        (⟨(ihom Y.obj).obj E, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom X.obj).obj E, inferInstance⟩) ≅
      ObjectProperty.homMk ((pre h'.hom).app E)) := by
  have hk (k : X ⟶ Y) :
      (mapHomotopyCategory (curry ((β_ _ _).hom ≫ comp X.obj Y.obj E))).obj
          (CatEnrichedOrdinary.homEquiv k) =
        CatEnrichedOrdinary.homEquiv (ObjectProperty.homMk ((pre k.hom).app E) :
          (⟨(ihom Y.obj).obj E, inferInstance⟩ : QCat.{u}) ⟶
            ⟨(ihom X.obj).obj E, inferInstance⟩) := by
    rw [homEquiv_eq_mk, homEquiv_eq_mk, mapHomotopyCategory_obj_mk,
      curry_braiding_comp_app_ihomObj₀Equiv_symm]
    simp only [ObjectProperty.homMk_hom]
  exact ⟨CatEnrichedOrdinary.isoEquiv.symm (eqToIso (hk h).symm ≪≫
    (mapHomotopyCategory (curry ((β_ _ _).hom ≫ comp X.obj Y.obj E))).mapIso
      (CatEnrichedOrdinary.isoEquiv α) ≪≫ eqToIso (hk h'))⟩

/-- A map of quasicategories is a categorical equivalence when it is an equivalence in the
bicategory of quasicategories: it admits a quasi-inverse together with invertible natural
transformations relating the two composites with the identities. -/
def IsCategoricalEquivalence (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (𝟙 X ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 Y)

/-- Categorical equivalences are the `1`-morphisms underlying equivalences in the bicategory of
quasicategories. -/
lemma isCategoricalEquivalence_iff_exists_equivalence (f : X ⟶ Y) :
    IsCategoricalEquivalence f ↔ ∃ e : Bicategory.Equivalence X Y, e.hom = f :=
  ⟨fun ⟨_, ⟨η⟩, ⟨ε⟩⟩ ↦ ⟨.mkOfAdjointifyCounit η ε, rfl⟩,
    fun ⟨e, he⟩ ↦ he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩

/-- A map `f : X ⟶ Y` of quasicategories is a categorical equivalence when some `g : Y ⟶ X` has
both composites `f ≫ g` and `g ≫ f` related to the identities by equivalences of the functor
quasicategories. -/
lemma isCategoricalEquivalence_of_isEquivalence_comp {f : X ⟶ Y} (g : Y ⟶ X)
    {α : Edge ((ihomObj₀Equiv X.obj X.obj).symm (f ≫ g).hom)
      ((ihomObj₀Equiv X.obj X.obj).symm (𝟙 X : X ⟶ X).hom)} (hα : α.IsEquivalence)
    {β : Edge ((ihomObj₀Equiv Y.obj Y.obj).symm (g ≫ f).hom)
      ((ihomObj₀Equiv Y.obj Y.obj).symm (𝟙 Y : Y ⟶ Y).hom)} (hβ : β.IsEquivalence) :
    IsCategoricalEquivalence f :=
  ⟨g, ⟨(nonempty_iso_of_isEquivalence hα).some.symm⟩, nonempty_iso_of_isEquivalence hβ⟩

namespace IsCategoricalEquivalence

/-- The identity of a quasicategory is a categorical equivalence. -/
lemma id (X : QCat.{u}) : IsCategoricalEquivalence (𝟙 X) :=
  (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨.id X, rfl⟩

/-- Categorical equivalences are closed under composition. -/
lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCategoricalEquivalence f)
    (hg : IsCategoricalEquivalence g) : IsCategoricalEquivalence (f ≫ g) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  obtain ⟨e', rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence g).1 hg
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨e.trans e', Bicategory.Equivalence.trans_hom e e'⟩

/-- An isomorphism of quasicategories is a categorical equivalence. -/
lemma of_isIso (f : X ⟶ Y) [IsIso f] : IsCategoricalEquivalence f :=
  ⟨inv f, ⟨eqToIso (IsIso.hom_inv_id f).symm⟩, ⟨eqToIso (IsIso.inv_hom_id f)⟩⟩

open MorphismProperty Limits in
/-- **A trivial fibration between quasicategories is a categorical equivalence.** -/
theorem of_rlp_monomorphisms {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p.hom) : IsCategoricalEquivalence p := by
  -- A section `s` of `p` is a quasi-inverse: `s ≫ p` is the identity, and a homotopy over `Y` from
  -- the identity of `X` to `p ≫ s` is an equivalence of `Fun(X, X)`, since its components lie over
  -- identities.
  have := (rlp_monomorphisms_iff.1 hp).1
  have := isSplitEpi_of_rlp_monomorphisms hp
  have hs : section_ p.hom ≫ p.hom = 𝟙 _ := IsSplitEpi.id p.hom
  let s : Y ⟶ X := ObjectProperty.homMk (section_ p.hom)
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms hp (𝟙 X.obj) (p.hom ≫ section_ p.hom)
    (by simp [hs])
  -- The component of `H` at `x` lies over the degenerate edge at `p x`, so it is an equivalence.
  have hα : ((ihomEdgeEquiv _ _).symm H).IsEquivalence := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
    rw [← Edge.isEquivalence_map_iff_of_rightFibration p.hom]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.hom.app _ x))
    rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    simp [← yonedaEquiv_comp, hH]
  -- The identities and composites of `1`-morphisms in the bicategory of quasicategories are those
  -- of the full subcategory `QCat` of `SSet` only up to unfolding, so `simp` does not see them:
  -- the maps underlying `𝟙 X` and `p ≫ s` are `𝟙 X.obj` and `p.hom ≫ section_ p.hom` by `rfl`.
  obtain ⟨η⟩ := nonempty_iso_of_isEquivalence (f := 𝟙 X) (g := p ≫ s)
    ((Edge.isEquivalence_ofEq_iff (e := (ihomEdgeEquiv _ _).symm H) rfl rfl).2 hα)
  have hε : s ≫ p = 𝟙 Y := by
    -- As above, the map underlying `s ≫ p` is `section_ p.hom ≫ p.hom` by definition.
    ext : 1
    exact hs
  exact (isCategoricalEquivalence_iff_exists_equivalence p).2
    ⟨.mkOfAdjointifyCounit η (eqToIso hε), rfl⟩

/-- Categorical equivalences are invariant under invertible `2`-morphisms. -/
lemma of_iso {f f' : X ⟶ Y} (i : f ≅ f') (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence f' := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit (e.unit ≪≫ Bicategory.whiskerRightIso i e.inv)
      (Bicategory.whiskerLeftIso e.inv i.symm ≪≫ e.counit), rfl⟩

/-- **Two out of three** for categorical equivalences: if `f` and `f ≫ g` are categorical
equivalences, so is `g`. -/
lemma of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCategoricalEquivalence f)
    (hfg : IsCategoricalEquivalence (f ≫ g)) : IsCategoricalEquivalence g := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  exact of_iso ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e.counit g ≪≫
    Bicategory.leftUnitor g)
    (((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩).comp hfg)

/-- **Two out of three** for categorical equivalences: if `g` and `f ≫ g` are categorical
equivalences, so is `f`. -/
lemma of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsCategoricalEquivalence g)
    (hfg : IsCategoricalEquivalence (f ≫ g)) : IsCategoricalEquivalence f := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  exact of_iso (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso f e.unit.symm ≪≫
    Bicategory.rightUnitor f)
    (hfg.comp ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩))

/-- Categorical equivalences are invariant under isomorphisms of maps: in a commuting square of
quasicategories whose vertical maps are isomorphisms of simplicial sets, one horizontal map is a
categorical equivalence exactly when the other is. -/
lemma iff_of_comm_iso {X' Y' : QCat.{u}} (a : X.obj ≅ X'.obj) (b : Y.obj ≅ Y'.obj)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : f.hom ≫ b.hom = a.hom ≫ f'.hom) :
    IsCategoricalEquivalence f ↔ IsCategoricalEquivalence f' := by
  let a' : X ≅ X' := ObjectProperty.isoMk Quasicategory a
  let b' : Y ≅ Y' := ObjectProperty.isoMk Quasicategory b
  have ha : a'.hom.hom = a.hom := by rw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  have hb : b'.hom.hom = b.hom := by rw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  -- Composition in the bicategory `QCat` is by definition composition in the full subcategory, so
  -- `comp_hom` computes both sides; `rw` does not see through the two category structures.
  have h' : f ≫ b'.hom = a'.hom ≫ f' := ObjectProperty.hom_ext _ <|
    calc (f ≫ b'.hom).hom
      _ = f.hom ≫ b'.hom.hom := ObjectProperty.FullSubcategory.comp_hom _ f b'.hom
      _ = a'.hom.hom ≫ f'.hom := by rw [ha, hb, h]
      _ = (a'.hom ≫ f').hom := (ObjectProperty.FullSubcategory.comp_hom _ a'.hom f').symm
  refine ⟨fun hf ↦ (of_isIso a'.hom).of_comp_left ?_, fun hf ↦ (of_isIso b'.hom).of_comp_right ?_⟩
  · rw [← h']
    exact hf.comp (of_isIso b'.hom)
  · rw [h']
    exact (of_isIso a'.hom).comp hf

/-- Two out of six for categorical equivalences, in its middle-map form. -/
lemma of_comp_of_comp {W : QCat.{u}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    (hfg : IsCategoricalEquivalence (f ≫ g)) (hgh : IsCategoricalEquivalence (g ≫ h)) :
    IsCategoricalEquivalence g := by
  obtain ⟨e₁, h₁⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).mp hfg
  let a := e₁.inv
  have ha : a ≫ (f ≫ g) ≅ 𝟙 Y := Bicategory.whiskerLeftIso _ (eqToIso h₁.symm) ≪≫ e₁.counit
  obtain ⟨e₂, h₂⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).mp hgh
  let b := e₂.inv
  have hb : 𝟙 X ≅ (g ≫ h) ≫ b := e₂.unit ≪≫ Bicategory.whiskerRightIso (eqToIso h₂) _
  have e : (a ≫ f) ≫ g ≅ 𝟙 Y := Bicategory.associator _ _ _ ≪≫ ha
  have d : 𝟙 X ≅ g ≫ h ≫ b := hb ≪≫ Bicategory.associator _ _ _
  have i : a ≫ f ≅ h ≫ b :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ d ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e _ ≪≫
        Bicategory.leftUnitor _
  exact (isCategoricalEquivalence_iff_exists_equivalence _).mpr
    ⟨.mkOfAdjointifyCounit (d ≪≫ Bicategory.whiskerLeftIso _ i.symm) e, rfl⟩

/-- Precomposition `Fun(Y, E) ⟶ Fun(X, E)` with a categorical equivalence `g : X ⟶ Y` is a
categorical equivalence, with quasi-inverse the precomposition with a quasi-inverse of `g`. -/
lemma pre_app {g : X ⟶ Y} (hg : IsCategoricalEquivalence g) (E : SSet.{u}) [Quasicategory E] :
    IsCategoricalEquivalence (X := ⟨(ihom Y.obj).obj E, inferInstance⟩)
      (Y := ⟨(ihom X.obj).obj E, inferInstance⟩) (ObjectProperty.homMk ((pre g.hom).app E)) := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  obtain ⟨α⟩ := nonempty_iso_homMk_pre_app e.counit E
  obtain ⟨β⟩ := nonempty_iso_homMk_pre_app e.unit E
  refine (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit (g := ObjectProperty.homMk ((pre e.inv.hom).app E))
      (eqToIso ?_ ≪≫ α.symm ≪≫ eqToIso ?_) (eqToIso ?_ ≪≫ β.symm ≪≫ eqToIso ?_), rfl⟩
  all_goals ext1
  -- The `1`-morphisms of the bicategory of quasicategories compose as maps of simplicial sets.
  · exact (NatTrans.congr_app (pre_id Y.obj) E).symm
  · exact NatTrans.congr_app (pre_map e.inv.hom e.hom.hom) E
  · exact (NatTrans.congr_app (pre_map e.hom.hom e.inv.hom) E).symm
  · exact NatTrans.congr_app (pre_id X.obj) E

/-- A map of quasicategories joined to a categorical equivalence by an equivalence of the functor
quasicategory `Fun(X, Y)` is a categorical equivalence. -/
lemma of_isEquivalence {f g : X ⟶ Y} (hf : IsCategoricalEquivalence f)
    (α : Edge ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ((ihomObj₀Equiv X.obj Y.obj).symm g.hom))
    (hα : α.IsEquivalence) : IsCategoricalEquivalence g :=
  of_iso (nonempty_iso_of_isEquivalence hα).some hf

/-- A categorical equivalence of quasicategories induces an equivalence of homotopy
categories. -/
lemma isEquivalence_mapHomotopyCategory {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) :
    (mapHomotopyCategory f.hom).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  let e {Z W : QCat.{u}} {h h' : Z ⟶ W} (α : h ≅ h') :
      mapHomotopyCategory h.hom ≅ mapHomotopyCategory h'.hom :=
    eqToIso (homotopyCategoryFunctor_obj h).symm ≪≫ (homotopyCategoryFunctor Z W).mapIso α ≪≫
      eqToIso (homotopyCategoryFunctor_obj h')
  exact (CategoryTheory.Equivalence.mk (mapHomotopyCategory f.hom) (mapHomotopyCategory g.hom)
    (eqToIso (mapHomotopyCategory_id X.obj).symm ≪≫ e η ≪≫
      eqToIso (mapHomotopyCategory_comp f.hom g.hom))
    (eqToIso (mapHomotopyCategory_comp g.hom f.hom).symm ≪≫ e ε ≪≫
      eqToIso (mapHomotopyCategory_id Y.obj))).isEquivalence_functor

open modelCategoryQuillen in
/-- **A categorical equivalence of quasicategories is fully faithful**: for all vertices `x` and
`y` of `X`, the map of right mapping spaces `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)` is a weak
equivalence. -/
theorem isFullyFaithful {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) : IsFullyFaithful f.hom := by
  -- For a quasi-inverse `g`, the composites `f ≫ g` and `g ≫ f` are isomorphic to identities, so
  -- the maps `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y) ⟶ Hom^R_X(g f x, g f y)` and
  -- `Hom^R_Y(f x, f y) ⟶ Hom^R_X(g f x, g f y) ⟶ Hom^R_Y(f g f x, f g f y)` induced by `f`, `g`
  -- and `f` have weak homotopy equivalences as composites. Two out of six concludes.
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  have hid (Z : QCat.{u}) (a b : Z.obj _⦋0⦌) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b (𝟙 Z.obj)) := by
    rw [rightMappingSpace.map_id]
    infer_instance
  refine ⟨fun x y ↦ ?_⟩
  have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (e.hom.hom ≫ e.inv.hom)) :=
    isWeakHomotopyEquivalence_map_of_iso e.unit x y (hid X x y)
  have h₂ : IsWeakHomotopyEquivalence (rightMappingSpace.map (e.hom.hom.app _ x)
      (e.hom.hom.app _ y) (e.inv.hom ≫ e.hom.hom)) :=
    isWeakHomotopyEquivalence_map_of_iso e.counit.symm _ _ (hid Y _ _)
  rw [rightMappingSpace.map_comp] at h₁ h₂
  have := IsWeakHomotopyEquivalence.of_comp_of_comp (rightMappingSpace.map x y e.hom.hom)
    (rightMappingSpace.map (e.hom.hom.app _ x) (e.hom.hom.app _ y) e.inv.hom)
    (rightMappingSpace.map _ _ e.hom.hom)
  have := IsWeakHomotopyEquivalence.of_postcomp (rightMappingSpace.map x y e.hom.hom)
    (rightMappingSpace.map (e.hom.hom.app _ x) (e.hom.hom.app _ y) e.inv.hom)
  exact weakEquivalence_of_isWeakHomotopyEquivalence _

/-- A categorical equivalence of quasicategories is essentially surjective: every vertex of the
target is joined by an equivalence to a vertex in its image. -/
lemma exists_isEquivalence {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) (y : Y.obj _⦋0⦌) :
    ∃ (x : X.obj _⦋0⦌) (e : Edge (f.hom.app _ x) y), e.IsEquivalence :=
  have := hf.isEquivalence_mapHomotopyCategory
  (essSurj_mapHomotopyCategory_iff f.hom).1 inferInstance y

/-- A categorical equivalence of quasicategories preserves and reflects equivalences, being fully
faithful (`SSet.Edge.isEquivalence_map_iff_of_isFullyFaithful`). -/
lemma isEquivalence_map_iff {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) {x₀ x₁ : X.obj _⦋0⦌}
    (e : Edge x₀ x₁) : (e.map f.hom).IsEquivalence ↔ e.IsEquivalence :=
  have := hf.isFullyFaithful
  Edge.isEquivalence_map_iff_of_isFullyFaithful f.hom e

end IsCategoricalEquivalence

end SSet.QCat

/-! ### Nerves of categories -/

section nerve

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

namespace CategoryTheory.Iso

open SSet

/-- A natural isomorphism `F ≅ G` gives an invertible `2`-morphism between the nerves of `F`
and `G` in the bicategory of quasicategories. -/
noncomputable def nerveMap {F G : C ⥤ D} (α : F ≅ G) :
    (ObjectProperty.homMk (nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ≅
      ObjectProperty.homMk (nerveMap G) :=
  let β : HomotopyCategory.mk
      (unitHomEquiv _ (Functor.natTransEquiv.symm (CategoryTheory.nerveMap F))) ≅
      .mk (unitHomEquiv _ (Functor.natTransEquiv.symm (CategoryTheory.nerveMap G))) :=
    eqToIso (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm ≪≫
      (mapHomotopyCategory (TauCeti.nerveFunctorCategoryToIhom C D)).mapIso
        α.toNerveHomotopyCategory ≪≫
      eqToIso (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G))
  { hom := .mk β.hom
    inv := .mk β.inv
    hom_inv_id := CatEnrichedOrdinary.Hom.ext _ _ β.hom_inv_id
    inv_hom_id := CatEnrichedOrdinary.Hom.ext _ _ β.inv_hom_id }

/-- The `2`-cell `α.nerveMap.hom` is the image under the comparison `N(C ⥤ D) ⟶ Fun(N C, N D)`
of the edge of `N(C ⥤ D)` given by `α.hom`. -/
@[simp]
lemma nerveMap_hom_base {F G : C ⥤ D} (α : F ≅ G) :
    α.nerveMap.hom.base =
      eqToHom (congrArg HomotopyCategory.mk
          (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm ≫
        HomotopyCategory.homMk ((nerve.edgeMk α.hom).map (TauCeti.nerveFunctorCategoryToIhom C D)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G)) := by
  -- `Hom.base (Hom.mk β.hom) = β.hom` holds by `CatEnrichedOrdinary.base_mk`, but `rw`/`simp`
  -- cannot rewrite the resulting `Iso.trans` and `Functor.mapIso` projections: the objects of
  -- `QCat` only become objects of `CatEnrichedOrdinary QCat` (as `homEquiv` expects) after
  -- unfolding, so the goal is not type-correct at implicit transparency. The `change` unfolds
  -- `nerveMap`, `Hom.base ∘ Hom.mk`, `Iso.trans_hom`, `eqToIso.hom` and `Functor.mapIso_hom`
  -- definitionally, leaving the middle factor `(mapHomotopyCategory _).map _`.
  change _ ≫ (mapHomotopyCategory _).map α.toNerveHomotopyCategory.hom ≫ _ = _
  rw [toNerveHomotopyCategory_hom]
  -- The remaining step is `mapHomotopyCategory_map_homMk`, which holds by `rfl`.
  rfl

/-- The `2`-cell `α.nerveMap.inv` is the image under the comparison `N(C ⥤ D) ⟶ Fun(N C, N D)`
of the edge of `N(C ⥤ D)` given by `α.inv`. -/
@[simp]
lemma nerveMap_inv_base {F G : C ⥤ D} (α : F ≅ G) :
    α.nerveMap.inv.base =
      eqToHom (congrArg HomotopyCategory.mk
          (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G)).symm ≫
        HomotopyCategory.homMk ((nerve.edgeMk α.inv).map (TauCeti.nerveFunctorCategoryToIhom C D)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)) := by
  -- As in `nerveMap_hom_base`, `change` unfolds `nerveMap`, `Hom.base ∘ Hom.mk`,
  -- `Iso.trans_inv`, `eqToIso.inv` and `Functor.mapIso_inv` definitionally, since the goal is not
  -- type-correct at implicit transparency for `rw`/`simp`. `Iso.trans_inv` reverses the order,
  -- so the composite is left-associated.
  change (_ ≫ (mapHomotopyCategory _).map α.toNerveHomotopyCategory.inv) ≫ _ = _
  rw [toNerveHomotopyCategory_inv]
  -- After `mapHomotopyCategory_map_homMk` (definitional), only reassociation remains.
  exact Category.assoc _ _ _

end CategoryTheory.Iso

namespace SSet.QCat

/-- A functor between categories is an equivalence exactly when its nerve is a categorical
equivalence of quasicategories. -/
lemma isCategoricalEquivalence_homMk_nerveMap_iff (F : C ⥤ D) :
    IsCategoricalEquivalence (X := ⟨nerve C, inferInstance⟩) (Y := ⟨nerve D, inferInstance⟩)
      (ObjectProperty.homMk (nerveMap F)) ↔ F.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨ObjectProperty.homMk (nerveMap F.inv),
    ⟨F.asEquivalence.unitIso.nerveMap⟩, ⟨F.asEquivalence.counitIso.nerveMap⟩⟩⟩
  -- The equivalence `ho (N E) ≌ E` is natural in `E`.
  let c (E : Type u) [Category.{u} E] := nerveHomotopyCategoryEquiv E
  let e := (c C).symm.trans
    ((@Functor.asEquivalence _ _ _ _ _ h.isEquivalence_mapHomotopyCategory).trans (c D))
  exact (e.changeFunctor (Functor.isoWhiskerLeft (c C).inverse
    (eqToIso (mapHomotopyCategory_nerveMap_comp_nerveHomotopyCategoryEquiv_functor F)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (c C).counitIso F ≪≫
      F.leftUnitor)).isEquivalence_functor

end SSet.QCat

end nerve

namespace SSet.HomotopyCategory

/-- **Vertices with the same image under a trivial fibration `q` are joined by an invertible edge
over a degenerate edge**: the edge is invertible in the homotopy category, and its image under `q`
is degenerate. -/
lemma exists_edge_isIso_homMk_of_rlp_monomorphisms {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) {a b : X _⦋0⦌}
    (h : q.app _ a = q.app _ b) :
    ∃ e : X.Edge a b, (e.map q).edge = (Edge.id (q.app _ a)).edge ∧ IsIso (homMk e) := by
  -- The vertices lie in a fiber of `q`, which is trivially fibrant over a point.
  let T := Subcomplex.ofSimplex (q.app _ b)
  have : Quasicategory T := quasicategory_of_isTerminal (Subcomplex.isTerminalOfSimplex _)
  let r : ((T.preimage q : X.Subcomplex) : SSet.{u}) ⟶ T := T.fromPreimage q
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r := fun _ _ i hi ↦
    have := hq i hi
    inferInstanceAs (HasLiftingProperty i (T.fromPreimage q))
  have : InnerFibration r := ⟨fun _ _ i hi ↦ by
    obtain ⟨hj₀, hj₁⟩ := hi
    exact hr _ (MorphismProperty.monomorphisms.infer_property _)⟩
  have : Quasicategory (T.preimage q) := quasicategory_of_innerFibration r
  have : (mapHomotopyCategory r).IsEquivalence :=
    (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨T.preimage q, ‹_›⟩)
      (Y := ⟨T, ‹_›⟩) (p := ObjectProperty.homMk r) hr).isEquivalence_mapHomotopyCategory
  let a' : ((T.preimage q : X.Subcomplex) : SSet.{u}) _⦋0⦌ :=
    ⟨a, by simpa [T, h] using Subcomplex.mem_ofSimplex_obj (q.app _ b)⟩
  let b' : ((T.preimage q : X.Subcomplex) : SSet.{u}) _⦋0⦌ :=
    ⟨b, Subcomplex.mem_ofSimplex_obj (q.app _ b)⟩
  have hab : r.app _ a' = r.app _ b' := Subtype.ext h
  obtain ⟨e, he⟩ := exists_edge_map_eq_of_rlp_monomorphisms hr ((Edge.id (r.app _ a')).ofEq rfl hab)
  have he' : (e.map r).edge = (Edge.id (r.app _ a')).edge := congrArg Edge.edge he
  have hi : IsIso ((mapHomotopyCategory r).map (homMk e)) := by
    rw [mapHomotopyCategory_map_homMk, homMk_eq_eqToHom hab he']
    exact (eqToIso (congrArg mk hab)).isIso_hom
  have : IsIso (homMk e) := isIso_of_reflects_iso _ (mapHomotopyCategory r)
  refine ⟨e.map (T.preimage q).ι, ?_, ?_⟩
  · have hr' : (T.preimage q).ι ≫ q = r ≫ T.ι := (T.fromPreimage_ι q).symm
    have hv : T.ι.app _ (r.app _ a') = q.app _ a :=
      (ConcreteCategory.congr_hom (congr_app hr' _) a').symm
    refine (Edge.map_map_edge_of_comp_eq e hr').trans ?_
    rw [Edge.map_comp, Edge.map_edge, he', ← Edge.map_edge, Edge.map_id, hv]
  · exact ((mapHomotopyCategory (T.preimage q).ι).mapIso (asIso (homMk e))).isIso_hom

/-- Vertices of a simplicial set with the same image under a trivial fibration are isomorphic in the
homotopy category. -/
lemma nonempty_iso_mk_of_rlp_monomorphisms {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) {a b : X _⦋0⦌}
    (h : q.app _ a = q.app _ b) : Nonempty (mk a ≅ mk b) :=
  let ⟨e, _, _⟩ := exists_edge_isIso_homMk_of_rlp_monomorphisms hq h
  ⟨asIso (homMk e)⟩

end SSet.HomotopyCategory
