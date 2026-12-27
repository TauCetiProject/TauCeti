/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace.Map
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import TauCeti.CategoryTheory.Subobject.FactorThru

/-!
# The cohomology spectral sequence of a filtered space with local coefficients

Let `X : ℤ → Set Y` be an increasing family of subsets of a space `Y` and `L` a local coefficient
system on `Y`. The filtration of the cochains of `Y` with values in `L` whose stage `F^p` consists
of the cochains vanishing on `X (p - 1)` (`TauCeti.LocalCoefficientSystem.cochainFiltration`) gives
a spectral sequence with

`E₁^{p,q} = H^{p+q}(X p, X (p - 1); L)`

(`TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequence`,
`TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceFirstPageXIso`), in the indexing of
`TauCeti.filteredSpaceCohomologySpectralSequence`, the case of constant coefficients. For the
preimages of the skeleta of the base of a fibration and a local system on the total space, it is the
cohomological Serre spectral sequence with local coefficients.

A map `g : Y ⟶ Y'` of filtered spaces and a morphism `η : g*L ⟶ K` of local systems induce a
morphism from the spectral sequence of `Y'` and `L` to that of `Y` and `K`
(`TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceMap`), functorial in the pair
`(g, η)`. On the first page it is the map induced by the maps of pairs
`(X p, X (p - 1)) ⟶ (X' p, X' (p - 1))`. If the maps on the quotients `F^p / F^{p+1}` are
quasi-isomorphisms, it is an isomorphism from the first page on
(`TauCeti.LocalCoefficientSystem.isIso_cochainFiltrationSpectralSequenceMap_hom_f`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequence`: the spectral sequence.
* `TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceFirstPageXIso`: its first page.
* `TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceMap`: the morphism of spectral
  sequences over `g` and `η`.

## Main results

* `LocalCoefficientSystem.cochainFiltrationSpectralSequenceFirstPageXIso_hom_naturality`: that
  morphism on the first page.
* `TauCeti.LocalCoefficientSystem.isIso_cochainFiltrationSpectralSequenceMap_hom_f`: a criterion for
  it to be an isomorphism from the first page on.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Chapter 5.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  {X'' : ℤ → Set Y''}

section

variable (L : LocalCoefficientSystem.{u, v, max v w} R Y) (hX : Monotone X)

include hX in
/-- The stages `F^p`, the cochains vanishing on `X (p - 1)`, form a decreasing filtration. -/
lemma antitone_cochainFiltration_sub_one :
    Antitone fun p : ℤ ↦ cochainFiltration L X (p - 1) :=
  fun _ _ h ↦ antitone_cochainFiltration L hX (by lia)

/-- **The cohomology spectral sequence of a filtered space with local coefficients.** For an
increasing family `X : ℤ → Set Y` of subsets and a local system `L` on `Y`, this is the spectral
sequence of the decreasing filtration of the cochains of `Y` with values in `L` whose stage `F^p` is
the cochains vanishing on `X (p - 1)`, in the classical cohomological indexing: it starts on page
`1`, its differentials are `d_r : E_r^{p,q} ⟶ E_r^{p+r,q-r+1}`, and
`E₁^{p,q} = H^{p+q}(X p, X (p - 1); L)`. -/
abbrev cochainFiltrationSpectralSequence :=
  CochainComplex.decreasingFiltrationSpectralSequence _ (antitone_cochainFiltration_sub_one L hX)

/-- The graded piece `F^p / F^{p+1}`, the cochains vanishing on `X (p - 1)` modulo those vanishing
on `X p`, is the complex of cochains of the pair `(X b, X a)` with values in the restriction of `L`,
reindexed along `ℕ ⊆ ℤ`, for `a = p - 1` and `b = p`. -/
def cochainFiltrationGradedIso (p a b : ℤ) (ha : a = p - 1) (hb : b = p) :
    cokernel (Subobject.ofLE (cochainFiltration L X (p + 1 - 1)) (cochainFiltration L X (p - 1))
        (antitone_cochainFiltration_sub_one L hX (by lia))) ≅
      ((TopPair.ofInclusion (hX (by lia : a ≤ b))).directCochainComplex
        ((TopPair.ofSubset (X b)).subspaceSystem L)).extend ComplexShape.embeddingUpNat :=
  Subobject.cokernelOfLEIsoOfEq (by rw [hb, add_sub_cancel_right]) (by rw [ha]) _
      (cochainFiltration_anti L (hX (by lia : a ≤ b))) ≪≫
    cochainFiltrationCokernelIso L (hX (by lia : a ≤ b))

/-- The identification of the graded piece `F^p / F^{p+1}` with the cochains of `(X b, X a)` is the
restriction of the cochains relative to `X (p - 1) = X a`. -/
@[reassoc (attr := simp)]
lemma π_cochainFiltrationGradedIso_hom (p a b : ℤ) (ha : a = p - 1) (hb : b = p) :
    cokernel.π _ ≫ (cochainFiltrationGradedIso L hX p a b ha hb).hom =
      Subobject.ofLE _ _ (by rw [ha]) ≫ (cochainFiltrationIso L X a).hom ≫
        extendMap (TopPair.directCochainComplexMap
          (TopTriple.innerToTotal.app (TopTriple.ofSubset (hX (by lia : a ≤ b)))) L)
          ComplexShape.embeddingUpNat := by
  rw [cochainFiltrationGradedIso, Iso.trans_hom, Subobject.π_cokernelOfLEIsoOfEq_hom_assoc]
  exact _ ≫= π_cochainFiltrationCokernelIso_hom L (hX (by lia : a ≤ b))

/-- **The first page.** The object at `(p, q)` on the first page is `Hⁿ(X p, X (p - 1); L)`, the
relative cohomology with values in the restriction of `L`, where `p + q = n`. The indices `p - 1`
and `p` are given as `a` and `b` together with equations, for flexibility. -/
def cochainFiltrationSpectralSequenceFirstPageXIso (p q a b : ℤ) (ha : a = p - 1) (hb : b = p)
    (n : ℕ) (hn : p + q = n) :
    ((cochainFiltrationSpectralSequence L hX).page 1).X (p, q) ≅
      (TopPair.ofInclusion (hX (by lia : a ≤ b))).directCohomology
        ((TopPair.ofSubset (X b)).subspaceSystem L) n :=
  CochainComplex.decreasingFiltrationSpectralSequenceFirstPageXIso _ _ p q ≪≫
    (homologyFunctor _ _ (p + q)).mapIso (cochainFiltrationGradedIso L hX p a b ha hb) ≪≫
      extendHomologyIso _ ComplexShape.embeddingUpNat hn.symm

/-- The identification of the first page is that of the first page of a decreasing filtration with
the cohomology of its graded pieces, followed by
`TauCeti.LocalCoefficientSystem.cochainFiltrationGradedIso` and by
`HomologicalComplex.extendHomologyIso`. -/
lemma cochainFiltrationSpectralSequenceFirstPageXIso_hom (p q a b : ℤ) (ha : a = p - 1)
    (hb : b = p) (n : ℕ) (hn : p + q = n) :
    (cochainFiltrationSpectralSequenceFirstPageXIso L hX p q a b ha hb n hn).hom =
      (CochainComplex.decreasingFiltrationSpectralSequenceFirstPageXIso _
          (antitone_cochainFiltration_sub_one L hX) p q).hom ≫
        homologyMap (cochainFiltrationGradedIso L hX p a b ha hb).hom (p + q) ≫
        (extendHomologyIso _ ComplexShape.embeddingUpNat hn.symm).hom :=
  (rfl)

/-- The first page vanishes in negative total degree `p + q`, since singular cochains are
concentrated in nonnegative degrees. -/
lemma isZero_cochainFiltrationSpectralSequence_page_one_X (p q : ℤ) (h : p + q < 0) :
    IsZero (((cochainFiltrationSpectralSequence L hX).page 1).X (p, q)) :=
  IsZero.of_iso ((extend_exactAt _ ComplexShape.embeddingUpNat _ fun n hn ↦ by
      rw [ComplexShape.embeddingUpNat_f] at hn
      lia).isZero_homology)
    (CochainComplex.decreasingFiltrationSpectralSequenceFirstPageXIso _ _ p q ≪≫
      (homologyFunctor _ _ (p + q)).mapIso
        (cochainFiltrationGradedIso L hX p (p - 1) p rfl rfl))

end

variable (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q))
  (g' : Y' ⟶ Y'') (hg' : ∀ q, Set.MapsTo g' (X' q) (X'' q))
  {K : LocalCoefficientSystem.{u, v, max v w} R Y}
  {L : LocalCoefficientSystem.{u, v, max v w} R Y'}
  {P : LocalCoefficientSystem.{u, v, max v w} R Y''}
  (η : (pullback g.hom).obj L ⟶ K) (η' : (pullback g'.hom).obj P ⟶ L)
  (hX : Monotone X) (hX' : Monotone X') (hX'' : Monotone X'')

/-- **The morphism of spectral sequences over a map of filtered spaces.** A map `g : Y ⟶ Y'`
carrying each `X q` into `X' q` and a morphism `η : g*L ⟶ K` of local systems induce a morphism from
the spectral sequence of `Y'` with values in `L` to that of `Y` with values in `K`. -/
def cochainFiltrationSpectralSequenceMap :
    cochainFiltrationSpectralSequence L hX' ⟶ cochainFiltrationSpectralSequence K hX :=
  CochainComplex.decreasingFiltrationSpectralSequenceMap _ _
    (extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat)
    fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η

/-- The morphism of spectral sequences over `g` and `η` is induced by the map
`TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap` of filtered complexes. -/
lemma cochainFiltrationSpectralSequenceMap_def :
    cochainFiltrationSpectralSequenceMap g hg η hX hX' =
      CochainComplex.decreasingFiltrationSpectralSequenceMap
        (antitone_cochainFiltration_sub_one L hX') (antitone_cochainFiltration_sub_one K hX)
        (extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat)
        fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η :=
  (rfl)

/-- The identity of a filtered space induces the identity of its spectral sequence. -/
@[simp]
lemma cochainFiltrationSpectralSequenceMap_id (h : ∀ q, Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    cochainFiltrationSpectralSequenceMap (𝟙 Y) h ((pullbackIdIso Y).hom.app K) hX hX = 𝟙 _ := by
  rw [cochainFiltrationSpectralSequenceMap,
    CochainComplex.decreasingFiltrationSpectralSequenceMap_congr
      (by rw [cochainComplexPullbackMap_id, extendMap_id]),
    CochainComplex.decreasingFiltrationSpectralSequenceMap_id]

/-- A composite of maps of filtered spaces induces the composite of the morphisms of spectral
sequences, in the opposite order. -/
@[reassoc]
lemma cochainFiltrationSpectralSequenceMap_comp
    (hgg' : ∀ q, Set.MapsTo (g ≫ g') (X q) (X'' q)) :
    cochainFiltrationSpectralSequenceMap g' hg' η' hX' hX'' ≫
        cochainFiltrationSpectralSequenceMap g hg η hX hX' =
      cochainFiltrationSpectralSequenceMap (g ≫ g') hgg'
        ((pullbackCompIso g.hom g'.hom).hom.app P ≫ (pullback g.hom).map η' ≫ η) hX hX'' := by
  -- The map over the composite is the composite of the maps of cochains.
  have e := (extendMap_comp (cochainComplexPullbackMap g' η') (cochainComplexPullbackMap g η)
    ComplexShape.embeddingUpNat).symm.trans
      (congrArg (extendMap · _) (cochainComplexPullbackMap_comp g g' η' η))
  symm
  rw [cochainFiltrationSpectralSequenceMap, cochainFiltrationSpectralSequenceMap,
    cochainFiltrationSpectralSequenceMap,
    CochainComplex.decreasingFiltrationSpectralSequenceMap_congr e.symm,
    CochainComplex.decreasingFiltrationSpectralSequenceMap_comp]

/-- The map on spectral sequences commutes with changes of coefficients. -/
@[reassoc]
lemma cochainFiltrationSpectralSequenceMap_naturality
    {J : LocalCoefficientSystem.{u, v, max v w} R Y}
    {N : LocalCoefficientSystem.{u, v, max v w} R Y'} {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback g.hom).obj L ⟶ K} {ζ : (pullback g.hom).obj N ⟶ J}
    (h : (pullback g.hom).map θ ≫ η = ζ ≫ θ')
    (h' : ∀ q, Set.MapsTo (𝟙 Y' : Y' ⟶ Y') (X' q) (X' q))
    (h'' : ∀ q, Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    cochainFiltrationSpectralSequenceMap (𝟙 Y') h' ((pullbackIdIso Y').hom.app N ≫ θ) hX' hX' ≫
        cochainFiltrationSpectralSequenceMap g hg η hX hX' =
      cochainFiltrationSpectralSequenceMap g hg ζ hX hX' ≫
        cochainFiltrationSpectralSequenceMap (𝟙 Y) h''
          ((pullbackIdIso Y).hom.app J ≫ θ') hX hX := by
  have e : extendMap (cochainComplexPullbackMap (𝟙 Y') ((pullbackIdIso Y').hom.app N ≫ θ))
        ComplexShape.embeddingUpNat ≫ extendMap (cochainComplexPullbackMap g η) _ =
      extendMap (cochainComplexPullbackMap g ζ) _ ≫
        extendMap (cochainComplexPullbackMap (𝟙 Y) ((pullbackIdIso Y).hom.app J ≫ θ')) _ := by
    rw [cochainComplexPullbackMap_id_left, cochainComplexPullbackMap_id_left,
      ← extendMap_comp, ← extendMap_comp, cochainComplexPullbackMap_naturality g h]
  unfold cochainFiltrationSpectralSequenceMap
  rw [← CochainComplex.decreasingFiltrationSpectralSequenceMap_comp _ _ _ _
      (fun p ↦ Subobject.factors_comp_of_factors
        (factors_cochainFiltration (p - 1) _ (h' _) ((pullbackIdIso Y').hom.app N ≫ θ))
        (factors_cochainFiltration _ g (hg _) η)),
    CochainComplex.decreasingFiltrationSpectralSequenceMap_congr e,
    CochainComplex.decreasingFiltrationSpectralSequenceMap_comp]

/-- The morphism on the graded piece `F^p / F^{p+1}` is
`TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelMap` at `p - 1 ≤ p`. -/
@[reassoc]
private lemma decreasingFiltrationGradedMap_comp_cokernelOfLEIsoOfEq_hom (p a b : ℤ)
    (ha : a = p - 1) (hb : b = p) :
    CochainComplex.decreasingFiltrationGradedMap (antitone_cochainFiltration_sub_one L hX')
        (antitone_cochainFiltration_sub_one K hX)
        (extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat)
        (fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η) p ≫
      (Subobject.cokernelOfLEIsoOfEq (by rw [hb, add_sub_cancel_right]) (by rw [ha]) _
        (cochainFiltration_anti K (hX (by lia : a ≤ b)))).hom =
    (Subobject.cokernelOfLEIsoOfEq (by rw [hb, add_sub_cancel_right]) (by rw [ha]) _
        (cochainFiltration_anti L (hX' (by lia : a ≤ b)))).hom ≫
      cochainFiltrationCokernelMap g (hg (a)) (hg b) η
        (hX (by lia)) (hX' (by lia)) := by
  have e : (cochainFiltration K X (p - 1)).factorThru _
      (factors_cochainFiltration (p - 1) g (hg _) η) = cochainFiltrationMap (p - 1) g (hg _) η := by
    rw [← cancel_mono (cochainFiltration K X (p - 1)).arrow, cochainFiltrationMap_arrow,
      Subobject.factorThru_arrow]
  have π₁ := CochainComplex.π_decreasingFiltrationGradedMap
    (hF := antitone_cochainFiltration_sub_one L hX')
    (hG := antitone_cochainFiltration_sub_one K hX) _
    (fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η) p
  subst ha
  rw [← cancel_epi (cokernel.π _), reassoc_of% π₁,
    Subobject.π_cokernelOfLEIsoOfEq_hom, Subobject.π_cokernelOfLEIsoOfEq_hom_assoc,
    π_cochainFiltrationCokernelMap, Subobject.ofLE_refl, Subobject.ofLE_refl, Category.id_comp,
    Category.id_comp, e]

/-- Under the identifications of the graded pieces with the cochains of the pairs
`(X p, X (p - 1))`, the morphism of graded pieces is induced by the map of pairs. -/
@[reassoc]
lemma decreasingFiltrationGradedMap_comp_cochainFiltrationGradedIso_hom (p a b : ℤ)
    (ha : a = p - 1) (hb : b = p) :
    CochainComplex.decreasingFiltrationGradedMap (antitone_cochainFiltration_sub_one L hX')
        (antitone_cochainFiltration_sub_one K hX)
        (extendMap (cochainComplexPullbackMap g η) ComplexShape.embeddingUpNat)
        (fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η) p ≫
      (cochainFiltrationGradedIso K hX p a b ha hb).hom =
    (cochainFiltrationGradedIso L hX' p a b ha hb).hom ≫
      extendMap (TopPair.directCochainComplexPullbackMap
        (filteredSpaceStepMap hX hX' g hg (by lia : a ≤ b))
        (pullbackSquareMap (filteredSpaceStepMap_fst_comp_ofSubset_map hX hX' g hg (by lia)) η))
        ComplexShape.embeddingUpNat := by
  rw [cochainFiltrationGradedIso, cochainFiltrationGradedIso, Iso.trans_hom, Iso.trans_hom,
    decreasingFiltrationGradedMap_comp_cokernelOfLEIsoOfEq_hom_assoc g hg η hX hX' p a b ha hb,
    cochainFiltrationCokernelMap_comp_cochainFiltrationCokernelIso_hom, Category.assoc]
  refine _ ≫= _ ≫= congrArg (extendMap · ComplexShape.embeddingUpNat) ?_
  exact TopPair.directCochainComplexPullbackMap_congr
    (filteredSpaceStepMap_def hX hX' g hg _).symm _ _ η

/-- **The morphism of spectral sequences on the first page.** Under the identifications of the first
pages with relative cohomology, the morphism of spectral sequences over `g` and `η` is, at `(p, q)`,
the map `Hⁿ(X' p, X' (p - 1); L) ⟶ Hⁿ(X p, X (p - 1); K)` induced by `g` and the restriction of `η`
to `X p`, where `p + q = n`. See `TopPair.homologyMap_directCochainComplexPullbackMap`
for the factorization into pullback and change of coefficients. -/
@[reassoc]
theorem cochainFiltrationSpectralSequenceFirstPageXIso_hom_naturality (p q a b : ℤ)
    (ha : a = p - 1) (hb : b = p) (n : ℕ) (hn : p + q = n) :
    ((cochainFiltrationSpectralSequenceMap g hg η hX hX').hom 1 le_rfl).f (p, q) ≫
        (cochainFiltrationSpectralSequenceFirstPageXIso K hX p q a b ha hb n hn).hom =
      (cochainFiltrationSpectralSequenceFirstPageXIso L hX' p q a b ha hb n hn).hom ≫
        homologyMap (TopPair.directCochainComplexPullbackMap
          (filteredSpaceStepMap hX hX' g hg (by lia : a ≤ b))
          (pullbackSquareMap (filteredSpaceStepMap_fst_comp_ofSubset_map hX hX' g hg (by lia))
            η)) n := by
  have e₁ := CochainComplex.decreasingFiltrationSpectralSequenceFirstPageXIso_hom_naturality
    (hF := antitone_cochainFiltration_sub_one L hX')
    (hG := antitone_cochainFiltration_sub_one K hX) _
    (fun p ↦ factors_cochainFiltration (p - 1) g (hg _) η) p q
  have e₂ := congrArg (homologyMap · (p + q))
    (decreasingFiltrationGradedMap_comp_cochainFiltrationGradedIso_hom g hg η hX hX' p a b ha hb)
  simp only [homologyMap_comp] at e₂
  have e₃ := extendHomologyIso_hom_naturality (TopPair.directCochainComplexPullbackMap
    (filteredSpaceStepMap hX hX' g hg (by lia : a ≤ b))
    (pullbackSquareMap (filteredSpaceStepMap_fst_comp_ofSubset_map hX hX' g hg (by lia)) η))
    ComplexShape.embeddingUpNat (j := n) (j' := p + q) hn.symm
  rw [cochainFiltrationSpectralSequenceMap, cochainFiltrationSpectralSequenceFirstPageXIso_hom,
    cochainFiltrationSpectralSequenceFirstPageXIso_hom, reassoc_of% e₁, reassoc_of% e₂, e₃,
    Category.assoc, Category.assoc]

/-- **The comparison theorem for maps of filtered spaces with local coefficients.** If a map over
`g` and `η` is a quasi-isomorphism on the quotients of the stages at `p - 1` and `p`, for every `p`,
then the induced morphism of spectral sequences is an isomorphism on every object of every page
`r ≥ 1`. -/
theorem isIso_cochainFiltrationSpectralSequenceMap_hom_f
    (h : ∀ p : ℤ, QuasiIso (cochainFiltrationCokernelMap g (hg (p - 1)) (hg p) η
        (hX (by lia)) (hX' (by lia))))
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((cochainFiltrationSpectralSequenceMap g hg η hX hX').hom r hr).f pq) := by
  rw [cochainFiltrationSpectralSequenceMap]
  refine CochainComplex.isIso_decreasingFiltrationSpectralSequenceMap_hom_f _ _ ?_ r hr pq
  intro p
  have e := decreasingFiltrationGradedMap_comp_cokernelOfLEIsoOfEq_hom g hg η hX hX' p (p - 1) p
    rfl rfl
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

end TauCeti.LocalCoefficientSystem
