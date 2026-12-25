/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality.CoefficientMap
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic

/-!
# Maps of filtered spaces and cochains with local coefficients

Let `Y` and `Y'` be spaces with families `X q` and `X' q` of subsets, `q : ℤ`, and let `g : Y ⟶ Y'`
be a map which carries each `X q` into `X' q`. Let `L` be a local coefficient system on `Y'`, `K`
one on `Y`, and `η : g*L ⟶ K` a morphism; the basic case is `K = g*L` with `η` the identity. The map
`C*(Y'; L) ⟶ C*(Y; K)` over `g` and `η` (`TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap`)
carries the cochains vanishing on `X' q` to cochains vanishing on `X q`. So it respects the
filtrations `TauCeti.LocalCoefficientSystem.cochainFiltration`
(`TauCeti.LocalCoefficientSystem.factors_cochainFiltration`) and induces maps of their stages and of
their quotients. Both are functorial, and natural in the local systems.

The stages and quotients are the cochains of the pairs `(Y, X q)` and `(X b, X a)`, and on them the
maps are those induced by the maps of pairs `(Y, X q) ⟶ (Y', X' q)` and `(X b, X a) ⟶ (X' b, X' a)`
(`TauCeti.filteredSpaceStepMap`), with the values changed along the restriction of `η`
(`TauCeti.LocalCoefficientSystem.cochainFiltrationMap_comp_cochainFiltrationIso_hom`,
`LocalCoefficientSystem.cochainFiltrationCokernelMap_comp_cochainFiltrationCokernelIso_hom`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainFiltrationMap`: the map on the stages.
* `TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelMap`: the map on the quotients.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Chapter 5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v w

namespace TauCeti.LocalCoefficientSystem

section Stage

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  {X'' : ℤ → Set Y''} (q : ℤ) (g : Y ⟶ Y') (hg : Set.MapsTo g (X q) (X' q))
  (g' : Y' ⟶ Y'') (hg' : Set.MapsTo g' (X' q) (X'' q))
  {K : LocalCoefficientSystem.{u, v, max v w} R Y}
  {L : LocalCoefficientSystem.{u, v, max v w} R Y'}
  {P : LocalCoefficientSystem.{u, v, max v w} R Y''}
  (η : (pullback g.hom).obj L ⟶ K) (η' : (pullback g'.hom).obj P ⟶ L)

/-- On the cochains relative to `X' q` and `X q`, the map over `g` and `η` is the map induced by
the map of pairs `(Y, X q) ⟶ (Y', X' q)`. -/
@[reassoc]
lemma cochainFiltrationι_comp_extendMap_cochainComplexPullbackMap :
    cochainFiltrationι L X' q ≫
        extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat =
      extendMap (TopPair.directCochainComplexPullbackMap (TopPair.ofSubsetMap g hg)
          (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L)
            (TopPair.ofSubsetMap_fst g hg)) ≫ η)) ComplexShape.embeddingUpNat ≫
        cochainFiltrationι K X q := by
  rw [cochainFiltrationι_def, cochainFiltrationι_def, ← extendMap_comp, ← extendMap_comp,
    TopPair.directCochainComplexPullbackMap_comp_directCochainComplexι]
  exact congrArg (fun φ ↦ extendMap ((TopPair.ofSubset (X' q)).directCochainComplexι L ≫ φ) _)
    (cochainComplexPullbackMap_eqToHom_comp (TopPair.ofSubsetMap_fst g hg) η).symm

include hg in
/-- **Maps of filtered spaces respect the filtrations of cochains.** A cochain of `Y'` with values
in `L` vanishing on `X' q` is sent by the map over `g : Y ⟶ Y'` and `η : g*L ⟶ K` to a cochain of
`Y` with values in `K` vanishing on `X q`, if `g` carries `X q` into `X' q`. -/
lemma factors_cochainFiltration :
    (cochainFiltration K X q).Factors ((cochainFiltration L X' q).arrow ≫
      extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat) := by
  rw [← cochainFiltrationIso_hom_comp_cochainFiltrationι, Category.assoc,
    cochainFiltrationι_comp_extendMap_cochainComplexPullbackMap q g hg, ← Category.assoc]
  refine Subobject.factors_of_factors_right _ ?_
  rw [cochainFiltration_def]
  exact Subobject.mk_factors_self _

/-- The map from the stage at `q` of the filtration of `C*(Y'; L)` to that of `C*(Y; K)` induced by
a map `g : Y ⟶ Y'` of filtered spaces and a morphism `η : g*L ⟶ K` of local systems. -/
def cochainFiltrationMap :
    (cochainFiltration L X' q : CochainComplex (ModuleCat.{max v w} R) ℤ) ⟶
      cochainFiltration K X q :=
  (cochainFiltration K X q).factorThru _ (factors_cochainFiltration q g hg η)

/-- The map on the stage at `q` is the restriction of the map of cochains over `g` and `η`. -/
@[reassoc (attr := simp)]
lemma cochainFiltrationMap_arrow :
    cochainFiltrationMap q g hg η ≫ (cochainFiltration K X q).arrow =
      (cochainFiltration L X' q).arrow ≫
        extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat :=
  Subobject.factorThru_arrow _ _ _

/-- Under the identifications of the stages with relative cochains, the map on the stage at `q` is
induced by the map of pairs `(Y, X q) ⟶ (Y', X' q)`. -/
@[reassoc]
lemma cochainFiltrationMap_comp_cochainFiltrationIso_hom :
    cochainFiltrationMap q g hg η ≫ (cochainFiltrationIso K X q).hom =
      (cochainFiltrationIso L X' q).hom ≫
        extendMap (TopPair.directCochainComplexPullbackMap (TopPair.ofSubsetMap g hg)
          (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L)
            (TopPair.ofSubsetMap_fst g hg)) ≫ η)) ComplexShape.embeddingUpNat := by
  rw [← cancel_mono (cochainFiltrationι K X q), Category.assoc,
    cochainFiltrationIso_hom_comp_cochainFiltrationι, cochainFiltrationMap_arrow, Category.assoc,
    ← cochainFiltrationι_comp_extendMap_cochainComplexPullbackMap,
    cochainFiltrationIso_hom_comp_cochainFiltrationι_assoc]

/-- The identity of a filtered space induces the identity on the stages. -/
@[simp]
lemma cochainFiltrationMap_id (h : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    cochainFiltrationMap q (𝟙 Y) h ((pullbackIdIso Y).hom.app K) = 𝟙 _ := by
  rw [← cancel_mono (cochainFiltration K X q).arrow]
  simp

/-- A composite of maps of filtered spaces induces on the stages the composite, in the opposite
order. -/
@[reassoc]
lemma cochainFiltrationMap_comp (hgg' : Set.MapsTo (g ≫ g') (X q) (X'' q)) :
    cochainFiltrationMap q g' hg' η' ≫ cochainFiltrationMap q g hg η =
      cochainFiltrationMap q (g ≫ g') hgg'
        ((pullbackCompIso g.hom g'.hom).hom.app P ≫ (pullback g.hom).map η' ≫ η) := by
  rw [← cancel_mono (cochainFiltration K X q).arrow]
  simp [← extendMap_comp, cochainComplexPullbackMap_comp]

/-- **Naturality in the coefficients.** The maps on the stages induced by `g` commute with the
changes of coefficients along `θ` on `Y'` and `θ'` on `Y` when the morphisms of local systems on `Y`
do. The changes of coefficients are the maps over the identities of `Y'` and `Y`. -/
@[reassoc]
lemma cochainFiltrationMap_naturality {J : LocalCoefficientSystem.{u, v, max v w} R Y}
    {N : LocalCoefficientSystem.{u, v, max v w} R Y'} {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback g.hom).obj L ⟶ K} {ζ : (pullback g.hom).obj N ⟶ J}
    (h : (pullback g.hom).map θ ≫ η = ζ ≫ θ')
    (h' : Set.MapsTo (𝟙 Y' : Y' ⟶ Y') (X' q) (X' q))
    (h'' : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    cochainFiltrationMap q (𝟙 Y') h' ((pullbackIdIso Y').hom.app N ≫ θ) ≫
        cochainFiltrationMap q g hg η =
      cochainFiltrationMap q g hg ζ ≫
        cochainFiltrationMap q (𝟙 Y) h'' ((pullbackIdIso Y).hom.app J ≫ θ') := by
  rw [← cancel_mono (cochainFiltration K X q).arrow]
  simp [← extendMap_comp, cochainComplexPullbackMap_naturality g h]

end Stage

section Pair

variable {Y Y' : TopCat.{v}} {X : ℤ → Set Y} {X' : ℤ → Set Y'} {a b : ℤ}
  (hX : X a ⊆ X b) (hX' : X' a ⊆ X' b) (g : Y ⟶ Y')
  (hga : Set.MapsTo g (X a) (X' a)) (hgb : Set.MapsTo g (X b) (X' b))

/-- The induced pair map only depends on the inclusions and preservation of both endpoints. -/
def filtrationPairMap :
    TopPair.ofInclusion hX ⟶ TopPair.ofInclusion hX' :=
  TopPair.ofInclusionMap _ _ ⟨hgb.restrict, g.hom.continuous.restrict hgb⟩
    fun _ hx ↦ hga hx

/-- The ambient component of the map of pairs `(X b, X a) ⟶ (X' b, X' a)` induced by `g` sends
`x` to `g x`. -/
@[simp]
lemma filtrationPairMap_fst_apply
    (x : (TopPair.ofInclusion hX).fst) :
    (TopPair.Hom.fst (filtrationPairMap hX hX' g hga hgb) x).val = g x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

/-- The subspace component of the map of pairs `(X b, X a) ⟶ (X' b, X' a)` induced by `g` sends
`x` to `g x`. -/
@[simp]
lemma filtrationPairMap_snd_apply
    (x : (TopPair.ofInclusion hX).snd) :
    (TopPair.Hom.snd (filtrationPairMap hX hX' g hga hgb) x).val = g x.val :=
  TopPair.ofInclusionMap_snd_apply _ _ x

/-- The ambient component of the map of pairs `(X b, X a) ⟶ (X' b, X' a)` induced by `g` commutes
with `g` and the inclusions of `X b` and `X' b`. -/
@[reassoc]
lemma filtrationPairMap_fst_comp_ofSubset_map :
    TopPair.Hom.fst (filtrationPairMap hX hX' g hga hgb) ≫ (TopPair.ofSubset (X' b)).map =
      (TopPair.ofSubset (X b)).map ≫ g := by
  ext x
  exact filtrationPairMap_fst_apply hX hX' g hga hgb x

end Pair

section Cokernel

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  {X'' : ℤ → Set Y''} {a b : ℤ} (g : Y ⟶ Y') (hga : Set.MapsTo g (X a) (X' a))
    (hgb : Set.MapsTo g (X b) (X' b))
  (g' : Y' ⟶ Y'') (hg'a : Set.MapsTo g' (X' a) (X'' a))
    (hg'b : Set.MapsTo g' (X' b) (X'' b))
  {K : LocalCoefficientSystem.{u, v, max v w} R Y}
  {L : LocalCoefficientSystem.{u, v, max v w} R Y'}
  {P : LocalCoefficientSystem.{u, v, max v w} R Y''}
  (η : (pullback g.hom).obj L ⟶ K) (η' : (pullback g'.hom).obj P ⟶ L)

variable (hX : X a ⊆ X b) (hX' : X' a ⊆ X' b) (hX'' : X'' a ⊆ X'' b)

/-- The maps on the stages commute with the inclusions of the stages. -/
@[reassoc]
lemma ofLE_comp_cochainFiltrationMap :
    Subobject.ofLE _ _ (cochainFiltration_anti L hX') ≫ cochainFiltrationMap a g hga η =
      cochainFiltrationMap b g hgb η ≫
        Subobject.ofLE _ _ (cochainFiltration_anti K hX) := by
  rw [← cancel_mono (cochainFiltration K X a).arrow]
  simp

/-- **The map on the quotients of the filtrations.** For `a ≤ b`, a map `g : Y ⟶ Y'` of filtered
spaces and a morphism `η : g*L ⟶ K` of local systems induce a map from the quotient of the stage at
`a` by the stage at `b` of the filtration of `C*(Y'; L)` to that of `C*(Y; K)`. -/
def cochainFiltrationCokernelMap :
    cokernel (Subobject.ofLE _ _ (cochainFiltration_anti L hX')) ⟶
      cokernel (Subobject.ofLE _ _ (cochainFiltration_anti K hX)) :=
  cokernel.map _ _ (cochainFiltrationMap b g hgb η) (cochainFiltrationMap a g hga η)
    (ofLE_comp_cochainFiltrationMap g hga hgb η hX hX').symm

/-- The map on the quotients is induced by the map on the stages at `a`. -/
@[reassoc (attr := simp)]
lemma π_cochainFiltrationCokernelMap :
    cokernel.π _ ≫ cochainFiltrationCokernelMap g hga hgb η hX hX' =
      cochainFiltrationMap a g hga η ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

/-- The identity of a filtered space induces the identity on the quotients. -/
@[simp]
lemma cochainFiltrationCokernelMap_id (ha : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X a) (X a))
    (hb : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X b) (X b)) :
    cochainFiltrationCokernelMap (𝟙 Y) ha hb (K := K) (L := K) ((pullbackIdIso Y).hom.app K)
      hX hX = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π _), π_cochainFiltrationCokernelMap, cochainFiltrationMap_id,
    Category.id_comp, Category.comp_id]

/-- A composite of maps of filtered spaces induces on the quotients the composite, in the opposite
order. -/
@[reassoc]
lemma cochainFiltrationCokernelMap_comp (hgg'a : Set.MapsTo (g ≫ g') (X a) (X'' a))
    (hgg'b : Set.MapsTo (g ≫ g') (X b) (X'' b)) :
    cochainFiltrationCokernelMap g' hg'a hg'b η' hX' hX'' ≫
        cochainFiltrationCokernelMap g hga hgb η hX hX' =
      cochainFiltrationCokernelMap (g ≫ g') hgg'a hgg'b
        ((pullbackCompIso g.hom g'.hom).hom.app P ≫ (pullback g.hom).map η' ≫ η) hX hX'' := by
  rw [← cancel_epi (cokernel.π _), π_cochainFiltrationCokernelMap_assoc,
    π_cochainFiltrationCokernelMap, π_cochainFiltrationCokernelMap,
    cochainFiltrationMap_comp_assoc a g hga g' hg'a η η' hgg'a]

/-- **Naturality in the coefficients on the quotients.** The maps on the quotients induced by `g`
commute with the changes of coefficients along `θ` on `Y'` and `θ'` on `Y` when the morphisms of
local systems on `Y` do. The changes of coefficients are the maps over the identities. -/
@[reassoc]
lemma cochainFiltrationCokernelMap_naturality {J : LocalCoefficientSystem.{u, v, max v w} R Y}
    {N : LocalCoefficientSystem.{u, v, max v w} R Y'} {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback g.hom).obj L ⟶ K} {ζ : (pullback g.hom).obj N ⟶ J}
    (h : (pullback g.hom).map θ ≫ η = ζ ≫ θ')
    (h'a : Set.MapsTo (𝟙 Y' : Y' ⟶ Y') (X' a) (X' a))
    (h'b : Set.MapsTo (𝟙 Y' : Y' ⟶ Y') (X' b) (X' b))
    (h''a : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X a) (X a))
    (h''b : Set.MapsTo (𝟙 Y : Y ⟶ Y) (X b) (X b)) :
    cochainFiltrationCokernelMap (𝟙 Y') h'a h'b ((pullbackIdIso Y').hom.app N ≫ θ) hX' hX' ≫
        cochainFiltrationCokernelMap g hga hgb η hX hX' =
      cochainFiltrationCokernelMap g hga hgb ζ hX hX' ≫
        cochainFiltrationCokernelMap (𝟙 Y) h''a h''b ((pullbackIdIso Y).hom.app J ≫ θ') hX hX := by
  rw [← cancel_epi (cokernel.π _), π_cochainFiltrationCokernelMap_assoc,
    π_cochainFiltrationCokernelMap, π_cochainFiltrationCokernelMap_assoc,
    π_cochainFiltrationCokernelMap, cochainFiltrationMap_naturality_assoc a g hga h h'a h''a]

/-- The square of `TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelMap` and restriction to
`X b`, for the cochain complexes of the pairs before reindexing. -/
private lemma directCochainComplexPullbackMap_comp_directCochainComplexMap_innerToTotal :
    TopPair.directCochainComplexPullbackMap (TopPair.ofSubsetMap g hga)
        (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L)
          (TopPair.ofSubsetMap_fst g hga)) ≫ η) ≫
      TopPair.directCochainComplexMap
        (TopTriple.innerToTotal.app (TopTriple.ofSubset hX)) K =
    TopPair.directCochainComplexMap
        (TopTriple.innerToTotal.app (TopTriple.ofSubset hX')) L ≫
      TopPair.directCochainComplexPullbackMap (filtrationPairMap hX hX' g hga hgb)
        (pullbackSquareMap (filtrationPairMap_fst_comp_ofSubset_map hX hX' g hga hgb) η) := by
  have w := filtrationPairMap_fst_comp_ofSubset_map hX hX' g hga hgb
  -- Both sides restrict a cochain of `Y'` to a cochain of `X b`: compare them there.
  refine (cancel_mono ((TopPair.ofInclusion hX).directCochainComplexι
    ((TopPair.ofSubset (X b)).subspaceSystem K))).1 ?_
  have h₁ := TopPair.directCochainComplexMap_comp_directCochainComplexι
    (TopTriple.innerToTotal.app (TopTriple.ofSubset hX)) K
  have h₂ := TopPair.directCochainComplexPullbackMap_comp_directCochainComplexι_assoc
    (TopPair.ofSubsetMap g hga) (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L)
      (TopPair.ofSubsetMap_fst g hga)) ≫ η)
    (cochainComplexPullback (TopPair.ofSubset (X b)).map K)
  rw [cochainComplexPullbackMap_eqToHom_comp (TopPair.ofSubsetMap_fst g hga) η] at h₂
  have h₃ := cochainComplexPullback_comp_cochainComplexPullbackMap_pullbackSquareMap w η
  have h₄ := TopPair.directCochainComplexMap_comp_directCochainComplexι_assoc
    (TopTriple.innerToTotal.app (TopTriple.ofSubset hX')) L
    (cochainComplexPullbackMap (TopPair.Hom.fst (filtrationPairMap hX hX' g hga hgb))
      (pullbackSquareMap w η))
  have h₅ := TopPair.directCochainComplexPullbackMap_comp_directCochainComplexι
    (filtrationPairMap hX hX' g hga hgb) (pullbackSquareMap w η)
  -- The pairs of a triple are those of the filtration only up to definitional unfolding, so the
  -- equations are composed as terms.
  exact (Category.assoc _ _ _).trans <| (_ ≫= h₁).trans <| h₂.trans <| (_ ≫= h₃.symm).trans <|
    h₄.symm.trans <| (_ ≫= h₅.symm).trans (Category.assoc _ _ _).symm

/-- **The map on the quotients is the map on the cochains of pairs.** Under the identifications
`TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelIso` of the quotients with the cochains of
the pairs `(X' b, X' a)` and `(X b, X a)`, the map on the quotients is induced by the map of pairs
`(X b, X a) ⟶ (X' b, X' a)` and the restriction of `η` to `X b`. -/
@[reassoc]
theorem cochainFiltrationCokernelMap_comp_cochainFiltrationCokernelIso_hom :
    cochainFiltrationCokernelMap g hga hgb η hX hX' ≫
        (cochainFiltrationCokernelIso K hX).hom =
      (cochainFiltrationCokernelIso L hX').hom ≫
        extendMap (TopPair.directCochainComplexPullbackMap (filtrationPairMap hX hX' g hga hgb)
          (pullbackSquareMap (filtrationPairMap_fst_comp_ofSubset_map hX hX' g hga hgb) η))
          ComplexShape.embeddingUpNat := by
  rw [← cancel_epi (cokernel.π _), π_cochainFiltrationCokernelMap_assoc,
    π_cochainFiltrationCokernelIso_hom, π_cochainFiltrationCokernelIso_hom_assoc]
  refine (cochainFiltrationMap_comp_cochainFiltrationIso_hom_assoc a g hga η _).trans
    ((_ ≫= ?_).trans (Category.assoc _ _ _).symm)
  exact (extendMap_comp _ _ _).symm.trans <| (congrArg (extendMap · _)
    (directCochainComplexPullbackMap_comp_directCochainComplexMap_innerToTotal
      g hga hgb η hX hX')).trans (extendMap_comp _ _ _)

end Cokernel

end TauCeti.LocalCoefficientSystem
