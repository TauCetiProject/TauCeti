/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Reindex
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.BoundedBelow
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
-- The classical-indexing spectral sequences are by definition reindexings of the native one.
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing

/-!
# Classical convergence of filtered complexes in the classical indexings

Without any stabilization of the pages, Weibel's Classical Convergence Theorem 5.5.1(2) for the
spectral sequence of a filtered complex of modules
(`CochainComplex.filtrationStrongConvergenceOfBoundedBelow`) passes to the classical indexings of
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing` through the reindexing of
convergence structures (`CategoryTheory.SpectralSequence.StrongConvergence.reindex`). If in each
degree some stage vanishes and every element lies in some stage, the homological spectral sequence
of an increasing filtration converges strongly to the homology of the complex
(`CochainComplex.homologicalFiltrationStrongConvergenceOfBoundedBelow`), and the spectral sequence
of a decreasing filtration converges strongly to the cohomology of the complex
(`CochainComplex.decreasingFiltrationStrongConvergenceOfBoundedAbove`), with no upper or lower
bound on the filtration respectively.

The limit pages are identified with the graded pieces under weaker hypotheses, those of a
classical convergence bound (`CochainComplex.hasClassicalConvergenceBound_spectralObject`): a
stage vanishing in the next degree and exhaustion in the previous degree. This gives
`E^∞_{p,q} ≅ F_p H_{p+q} / F_{p-1} H_{p+q}`
(`CochainComplex.homologicalFiltrationSpectralSequenceLimitPageIsoGraded`) and
`E_∞^{p,q} ≅ F^p H^{p+q} / F^{p+1} H^{p+q}`
(`CochainComplex.decreasingFiltrationSpectralSequenceLimitPageIsoGraded`).

Both identifications are natural in maps of filtered complexes: a morphism `f : K ⟶ L` sending each
stage of the filtration of `K` into the corresponding stage of the filtration of `L` induces a map
of limit pages, which they carry to the map that `f` induces on the graded pieces of the
(co)homology
(`CochainComplex.homologicalFiltrationSpectralSequenceLimitPageIsoGraded_hom_naturality`,
`CochainComplex.decreasingFiltrationSpectralSequenceLimitPageIsoGraded_hom_naturality`). This
follows from the naturality of classical convergence in the native indexing
(`HasClassicalConvergenceBound.limitPageMap_comp_limitPageIsoGr_hom` in the namespace
`CategoryTheory.Abelian.SpectralObject`) through the reindexing
(`CategoryTheory.SpectralSequence.WeakConvergence.limitPageMap_comp_reindex_comparison_hom`).

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Theorem 5.5.1.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

universe v

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ}

/-- **Weibel's Classical Convergence Theorem 5.5.1(2) in homological indexing.** Let `F` be an
increasing filtration of a complex of modules, read as a chain complex with `K^{-m} = C_m`.
Suppose that for every cohomological degree `n` in `I` some stage `F_s` vanishes in degrees `n` and
`n + 1`, and that every element of `K^{n-1}` and of `K^n` lies in some stage. Then the homological
spectral sequence of `F` converges strongly, in the degrees of `I`, to the cohomology of `K`
(`CochainComplex.filtrationAbutmentIso`) filtered by the images of the cohomology of the stages.
The bidegree assignment is that of the native positions read through
`CochainComplex.homologicalFiltrationBidegreeEquiv`: the object at `(p, q)` has total degree
`-(p + q)` and filtration degree `1 - 2p - q`, and the graded piece of the abutment there is
`F_p H_{p+q} / F_{p-1} H_{p+q}`
(`CochainComplex.homologicalFiltrationSpectralSequenceLimitPageIsoGraded`). No upper bound on the
filtration is assumed, and the lower bound may depend on the degree. -/
noncomputable def homologicalFiltrationStrongConvergenceOfBoundedBelow (F : ℤ → Subobject K)
    (hF : Monotone F) (I : Set ℤ)
    (hs : ∀ n ∈ I, ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X n) ∧
      IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (n + 1)))
    (hex : ∀ n ∈ I, ∀ x : K.X n, ∃ i, x ∈ LinearMap.range ((F i).arrow.f n).hom)
    (hex' : ∀ n ∈ I, ∀ x : K.X (n - 1), ∃ i, x ∈ LinearMap.range ((F i).arrow.f (n - 1)).hom) :
    (homologicalFiltrationSpectralSequence F hF).StrongConvergence
      ((TauCeti.BidegreeAssignment.cohomological 2).comap 1 homologicalFiltrationBidegreeEquiv
        homologicalFiltrationBidegreeEquiv.injective
        (fun r i j ↦ (homologicalFiltrationBidegreeEquiv_rel_iff r i j).1) (by lia)) I
      (spectralObject (filtrationFunctor F hF)).filteredAbutment :=
  (filtrationStrongConvergenceOfBoundedBelow F hF I hs hex hex').reindex 1
    homologicalFiltrationBidegreeEquiv homologicalFiltrationBidegreeEquiv_rel_iff (by lia)

/-- **The limit page of the homological spectral sequence of a filtration bounded below.** Let `F`
be an increasing filtration of a complex of modules, read as a chain complex with `K^{-m} = C_m`.
Suppose that some stage `F_s` vanishes in degree `-(p + q) + 1`, and that every element of
`K^{-(p+q)-1}` lies in some stage. Then the limit page at `(p, q)` is the graded piece
`F_p H_{p+q} / F_{p-1} H_{p+q}` of the induced filtration of `H_{p+q}(K)`. -/
noncomputable def homologicalFiltrationSpectralSequenceLimitPageIsoGraded (F : ℤ → Subobject K)
    (hF : Monotone F) (p q : ℤ)
    (hs : ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (-(p + q) + 1)))
    (hex' : ∀ x : K.X (-(p + q) - 1), ∃ i,
      x ∈ LinearMap.range ((F i).arrow.f (-(p + q) - 1)).hom) :
    (homologicalFiltrationSpectralSequence F hF).limitPage (p, q) ≅
      cokernel ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap (p - 1)
        (-(p + q))) :=
  (((spectralObject (filtrationFunctor F hF)).weakConvergenceOfHasClassicalConvergenceBound
      {-(p + q)} fun n hn ↦ by
        obtain ⟨s, hs⟩ := hs
        rw [Set.mem_singleton_iff.1 hn]
        exact ⟨s, hasClassicalConvergenceBound_spectralObject F hF hs hex'⟩).reindex 1
      homologicalFiltrationBidegreeEquiv homologicalFiltrationBidegreeEquiv_rel_iff
      (by lia)).comparison (p, q)
      (by simp only [TauCeti.BidegreeAssignment.comap_deg,
        TauCeti.BidegreeAssignment.cohomological_deg, homologicalFiltrationBidegreeEquiv_apply,
        Set.mem_singleton_iff]; lia) ≪≫
    eqToIso (by
      simp only [TauCeti.BidegreeAssignment.comap_deg, TauCeti.BidegreeAssignment.comap_fil,
        TauCeti.BidegreeAssignment.cohomological_deg, TauCeti.BidegreeAssignment.cohomological_fil,
        homologicalFiltrationBidegreeEquiv_apply]
      rw [show 1 - 2 * p - q + (p - 1) = -(p + q) by lia]) ≪≫
    ((spectralObject (filtrationFunctor F hF)).EInftyIsoGr (-(p + q)) (1 - 2 * p - q)).symm ≪≫
    eqToIso (by rw [show -(p + q) - (1 - 2 * p - q) = p - 1 by lia]) ≪≫
    (spectralObject (filtrationFunctor F hF)).EInftyIsoCokernel (p - 1) (-(p + q))

/-- A stage of `F` vanishing in degree `n` is a stage of `F ∘ Neg.neg` vanishing there. -/
private lemma isZero_X_comp_neg {F : ℤ → Subobject K} {s n : ℤ}
    (h : IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X n)) :
    IsZero (((F ∘ Neg.neg) (-s) : CochainComplex (ModuleCat.{v} R) ℤ).X n) := by
  rwa [Function.comp_apply, neg_neg]

/-- Exhaustion of `K^m` by the stages of `F` is exhaustion by the stages of `F ∘ Neg.neg`. -/
private lemma exists_mem_range_comp_neg {F : ℤ → Subobject K} {m : ℤ}
    (hex : ∀ x : K.X m, ∃ i, x ∈ LinearMap.range ((F i).arrow.f m).hom) (x : K.X m) :
    ∃ i, x ∈ LinearMap.range (((F ∘ Neg.neg) i).arrow.f m).hom := by
  obtain ⟨i, h⟩ := hex x
  exact ⟨-i, by rwa [Function.comp_apply, neg_neg]⟩

/-- **Weibel's Classical Convergence Theorem 5.5.1(2) for a decreasing filtration.** Let `F` be a
decreasing filtration of a complex of modules. Suppose that for every degree `n` in `I` some stage
`F^s` vanishes in degrees `n` and `n + 1`, and that every element of `K^{n-1}` and of `K^n` lies in
some stage. Then the spectral sequence of `F` converges strongly, in the degrees of `I`, to the
cohomology of `K` filtered by the images of the cohomology of the stages. The bidegree assignment is
that of the native positions read through `CochainComplex.decreasingFiltrationBidegreeEquiv`: the
object at `(p, q)` has total degree `p + q` and filtration degree `2p + q + 1`, and the graded piece
of the abutment there is `F^p H^{p+q} / F^{p+1} H^{p+q}`
(`CochainComplex.decreasingFiltrationSpectralSequenceLimitPageIsoGraded`). No lower bound on the
filtration is assumed, and the vanishing stage may depend on the degree. -/
noncomputable def decreasingFiltrationStrongConvergenceOfBoundedAbove (F : ℤ → Subobject K)
    (hF : Antitone F) (I : Set ℤ)
    (hs : ∀ n ∈ I, ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X n) ∧
      IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (n + 1)))
    (hex : ∀ n ∈ I, ∀ x : K.X n, ∃ i, x ∈ LinearMap.range ((F i).arrow.f n).hom)
    (hex' : ∀ n ∈ I, ∀ x : K.X (n - 1), ∃ i, x ∈ LinearMap.range ((F i).arrow.f (n - 1)).hom) :
    (decreasingFiltrationSpectralSequence F hF).StrongConvergence
      ((TauCeti.BidegreeAssignment.cohomological 2).comap 1 decreasingFiltrationBidegreeEquiv
        decreasingFiltrationBidegreeEquiv.injective
        (fun r i j ↦ (decreasingFiltrationBidegreeEquiv_rel_iff r i j).1) (by lia)) I
      (spectralObject (filtrationFunctor _ (hF.comp fun _ _ h ↦ neg_le_neg h))).filteredAbutment :=
  (filtrationStrongConvergenceOfBoundedBelow _ (hF.comp fun _ _ h ↦ neg_le_neg h) I
      (fun n hn ↦ by
        obtain ⟨s, h⟩ := hs n hn
        exact ⟨-s, isZero_X_comp_neg h.1, isZero_X_comp_neg h.2⟩)
      (fun n hn ↦ exists_mem_range_comp_neg (hex n hn))
      (fun n hn ↦ exists_mem_range_comp_neg (hex' n hn))).reindex 1
    decreasingFiltrationBidegreeEquiv decreasingFiltrationBidegreeEquiv_rel_iff (by lia)

/-- **The limit page of the spectral sequence of a decreasing filtration bounded above.** Let `F` be
a decreasing filtration of a complex of modules. Suppose that some stage `F^s` vanishes in degree
`p + q + 1`, and that every element of `K^{p+q-1}` lies in some stage. Then the limit page at
`(p, q)` is the graded piece `F^p H^{p+q} / F^{p+1} H^{p+q}` of the induced filtration of
`H^{p+q}(K)`. -/
noncomputable def decreasingFiltrationSpectralSequenceLimitPageIsoGraded (F : ℤ → Subobject K)
    (hF : Antitone F) (p q : ℤ)
    (hs : ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (p + q + 1)))
    (hex' : ∀ x : K.X (p + q - 1), ∃ i, x ∈ LinearMap.range ((F i).arrow.f (p + q - 1)).hom) :
    (decreasingFiltrationSpectralSequence F hF).limitPage (p, q) ≅
      cokernel (Abelian.SpectralObject.abutmentFiltrationMap
        (spectralObject (filtrationFunctor _ (hF.comp fun _ _ h ↦ neg_le_neg h))) (-p - 1)
        (p + q)) :=
  (((spectralObject (filtrationFunctor _
      (hF.comp fun _ _ h ↦ neg_le_neg h))).weakConvergenceOfHasClassicalConvergenceBound
      {p + q} fun n hn ↦ by
        obtain ⟨s, hs⟩ := hs
        rw [Set.mem_singleton_iff.1 hn]
        exact ⟨-s, hasClassicalConvergenceBound_spectralObject _ _ (isZero_X_comp_neg hs)
          (exists_mem_range_comp_neg hex')⟩).reindex 1
      decreasingFiltrationBidegreeEquiv decreasingFiltrationBidegreeEquiv_rel_iff
      (by lia)).comparison (p, q)
      (by simp only [TauCeti.BidegreeAssignment.comap_deg,
        TauCeti.BidegreeAssignment.cohomological_deg, decreasingFiltrationBidegreeEquiv_apply,
        Set.mem_singleton_iff]; lia) ≪≫
    eqToIso (by
      simp only [TauCeti.BidegreeAssignment.comap_deg, TauCeti.BidegreeAssignment.comap_fil,
        TauCeti.BidegreeAssignment.cohomological_deg, TauCeti.BidegreeAssignment.cohomological_fil,
        decreasingFiltrationBidegreeEquiv_apply]
      rw [show 2 * p + q + 1 + (-p - 1) = p + q by lia]) ≪≫
    ((spectralObject (filtrationFunctor _ (hF.comp fun _ _ h ↦ neg_le_neg h))).EInftyIsoGr (p + q)
      (2 * p + q + 1)).symm ≪≫
    eqToIso (by rw [show p + q - (2 * p + q + 1) = -p - 1 by lia]) ≪≫
    (spectralObject (filtrationFunctor _ (hF.comp fun _ _ h ↦ neg_le_neg h))).EInftyIsoCokernel
      (-p - 1) (p + q)

/-! ### Naturality of the limit pages -/

section Naturality

/-- Passing from a graded piece `gr^m H^n` of the abutment, given up to equalities of indices, to
the cokernel `F_{q+1} H^n / F_q H^n` with `q = n - m`, through `E∞`, intertwines the maps induced by
a morphism of spectral objects. -/
private lemma gr_map_comp_hom_eq_hom_comp_abutmentGradedMap
    {X Y : Abelian.SpectralObject (ModuleCat.{v} R) EInt} (φ : X ⟶ Y) {a b m n q : ℤ}
    (ha : a = m) (hb : b = n) (hq : n - m = q)
    (hX : (FilteredObject.gr a).obj (X.filteredAbutment b) =
      (FilteredObject.gr m).obj (X.filteredAbutment n))
    (hY : (FilteredObject.gr a).obj (Y.filteredAbutment b) =
      (FilteredObject.gr m).obj (Y.filteredAbutment n))
    (hX' : X.EInfty (n - m) n = X.EInfty q n) (hY' : Y.EInfty (n - m) n = Y.EInfty q n) :
    (FilteredObject.gr a).map ((Abelian.SpectralObject.filteredAbutmentFunctor b).map φ) ≫
        (eqToIso hY ≪≫ (Y.EInftyIsoGr n m).symm ≪≫ eqToIso hY' ≪≫ Y.EInftyIsoCokernel q n).hom =
      (eqToIso hX ≪≫ (X.EInftyIsoGr n m).symm ≪≫ eqToIso hX' ≪≫ X.EInftyIsoCokernel q n).hom ≫
        Abelian.SpectralObject.abutmentGradedMap φ q n := by
  subst ha hb hq
  have h : (FilteredObject.gr a).map ((Abelian.SpectralObject.filteredAbutmentFunctor b).map φ) ≫
      (Y.EInftyIsoGr b a).inv =
        (X.EInftyIsoGr b a).inv ≫ Abelian.SpectralObject.EInftyMap φ (b - a) b := by
    rw [Iso.comp_inv_eq, Category.assoc, Abelian.SpectralObject.EInftyIsoGr_hom_naturality,
      Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.assoc, reassoc_of% h, Abelian.SpectralObject.EInftyIsoCokernel_hom_naturality]

/-- Both limit-page identifications of this file are the comparison of the classical convergence
of a spectral object in a single total degree `n`, reindexed along a bijection `e` of the
positions, followed by the passage from the graded piece `gr^m H^n` to the cokernel
`F_{k+1} H^n / F_k H^n`. Such a composite intertwines the map of limit pages induced by a morphism
`φ` of spectral objects with the map of graded pieces induced by `φ`. -/
private lemma reindexMap_limitPageMap_comp_comparison_trans_hom {c' : ℤ → ComplexShape (ℤ × ℤ)}
    {X Y : Abelian.SpectralObject (ModuleCat.{v} R) EInt} (φ : X ⟶ Y) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (he : ∀ r i j, (c' r).Rel i j ↔
      (ComplexShape.up' (⟨r + 1, 1 - (r + 1)⟩ : ℤ × ℤ)).Rel (e i) (e j))
    (j : ℤ × ℤ) {n m k : ℤ} (hn : n = (e j).1 + (e j).2) (hm : (e j).1 = m) (hk : n - m = k)
    (hIX : ∀ n' ∈ ({n} : Set ℤ), ∃ a, X.HasClassicalConvergenceBound n' a)
    (hIY : ∀ n' ∈ ({n} : Set ℤ), ∃ a, Y.HasClassicalConvergenceBound n' a)
    (hI : (e j).1 + (e j).2 ∈ ({n} : Set ℤ)) :
    (SpectralSequence.reindexMap 1 e he (show (2 : ℤ) ≤ 1 + 1 by norm_num)
        (Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
          φ)).limitPageMap j ≫
        (((Y.weakConvergenceOfHasClassicalConvergenceBound {n} hIY).reindex 1 e he
            (show (2 : ℤ) ≤ 1 + 1 by norm_num)).comparison j hI ≪≫
          eqToIso (by
            simp only [TauCeti.BidegreeAssignment.comap_fil, TauCeti.BidegreeAssignment.comap_deg,
              TauCeti.BidegreeAssignment.cohomological_fil,
              TauCeti.BidegreeAssignment.cohomological_deg]
            rw [← hn, hm]) ≪≫ (Y.EInftyIsoGr n m).symm ≪≫ eqToIso (by rw [hk]) ≪≫
          Y.EInftyIsoCokernel k n).hom =
      (((X.weakConvergenceOfHasClassicalConvergenceBound {n} hIX).reindex 1 e he
            (show (2 : ℤ) ≤ 1 + 1 by norm_num)).comparison j hI ≪≫
          eqToIso (by
            simp only [TauCeti.BidegreeAssignment.comap_fil, TauCeti.BidegreeAssignment.comap_deg,
              TauCeti.BidegreeAssignment.cohomological_fil,
              TauCeti.BidegreeAssignment.cohomological_deg]
            rw [← hn, hm]) ≪≫ (X.EInftyIsoGr n m).symm ≪≫ eqToIso (by rw [hk]) ≪≫
          X.EInftyIsoCokernel k n).hom ≫
        Abelian.SpectralObject.abutmentGradedMap φ k n := by
  obtain ⟨a, hX⟩ := hIX n rfl
  obtain ⟨b, hY⟩ := hIY n rfl
  rw [hn] at hX hY
  -- In the native indexing, the comparisons with the graded pieces are natural.
  have h₀ := hX.limitPageMap_comp_limitPageIsoGr_hom φ hY (e j) rfl
  rw [← Abelian.SpectralObject.weakConvergenceOfHasClassicalConvergenceBound_comparison _ _ hIX _
      hI hX,
    ← Abelian.SpectralObject.weakConvergenceOfHasClassicalConvergenceBound_comparison _ _ hIY _
      hI hY] at h₀
  -- Reindexing keeps this; then pass from the graded pieces to the cokernels. The composite
  -- isomorphisms are these two steps, by `Iso.trans_hom`.
  exact ((CommSq.mk (SpectralSequence.WeakConvergence.limitPageMap_comp_reindex_comparison_hom
    1 e he _ _ _ _ j hI _ h₀)).vert_comp (CommSq.mk
      (gr_map_comp_hom_eq_hom_comp_abutmentGradedMap φ hm hn.symm hk _ _ _ _))).w

variable {L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- **The limit page of the homological spectral sequence is natural.** Let `f : K ⟶ L` send each
stage `F_p` of an increasing filtration of `K` into the stage `G_p` of an increasing filtration of
`L`. The identifications `E^∞_{p,q} ≅ F_p H_{p+q} / F_{p-1} H_{p+q}` of the limit pages
(`CochainComplex.homologicalFiltrationSpectralSequenceLimitPageIsoGraded`) carry the map of limit
pages induced by `f` to the map of graded pieces of the homology induced by `f`
(`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap`). -/
@[reassoc]
theorem homologicalFiltrationSpectralSequenceLimitPageIsoGraded_hom_naturality
    {F : ℤ → Subobject K} {hF : Monotone F} {G : ℤ → Subobject L} {hG : Monotone G} (f : K ⟶ L)
    (hf : ∀ p, (G p).Factors ((F p).arrow ≫ f)) (p q : ℤ)
    (hsF : ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (-(p + q) + 1)))
    (hexF : ∀ x : K.X (-(p + q) - 1), ∃ i,
      x ∈ LinearMap.range ((F i).arrow.f (-(p + q) - 1)).hom)
    (hsG : ∃ s, IsZero ((G s : CochainComplex (ModuleCat.{v} R) ℤ).X (-(p + q) + 1)))
    (hexG : ∀ x : L.X (-(p + q) - 1), ∃ i,
      x ∈ LinearMap.range ((G i).arrow.f (-(p + q) - 1)).hom) :
    (homologicalFiltrationSpectralSequenceMap hF hG f hf).limitPageMap (p, q) ≫
        (homologicalFiltrationSpectralSequenceLimitPageIsoGraded G hG p q hsG hexG).hom =
      (homologicalFiltrationSpectralSequenceLimitPageIsoGraded F hF p q hsF hexF).hom ≫
        Abelian.SpectralObject.abutmentGradedMap
          (spectralObjectMap (filtrationFunctorMap hF hG f hf)) (p - 1) (-(p + q)) := by
  obtain ⟨s, hs⟩ := hsF
  obtain ⟨t, ht⟩ := hsG
  unfold homologicalFiltrationSpectralSequenceLimitPageIsoGraded
    homologicalFiltrationSpectralSequenceMap
  exact reindexMap_limitPageMap_comp_comparison_trans_hom _ _ _ (p, q)
    (by simp only [homologicalFiltrationBidegreeEquiv_apply]; lia)
    (by simp only [homologicalFiltrationBidegreeEquiv_apply]) (by lia)
    (fun n hn ↦ ⟨s, Set.mem_singleton_iff.1 hn ▸ hasClassicalConvergenceBound_spectralObject F hF
      hs hexF⟩)
    (fun n hn ↦ ⟨t, Set.mem_singleton_iff.1 hn ▸ hasClassicalConvergenceBound_spectralObject G hG
      ht hexG⟩)
    (by simp only [homologicalFiltrationBidegreeEquiv_apply, Set.mem_singleton_iff]; lia)

/-- **The limit page of the spectral sequence of a decreasing filtration is natural.** Let
`f : K ⟶ L` send each stage `F^p` of a decreasing filtration of `K` into the stage `G^p` of a
decreasing filtration of `L`. The identifications `E_∞^{p,q} ≅ F^p H^{p+q} / F^{p+1} H^{p+q}` of the
limit pages (`CochainComplex.decreasingFiltrationSpectralSequenceLimitPageIsoGraded`) carry the map
of limit pages induced by `f` to the map of graded pieces of the cohomology induced by `f`
(`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap`). -/
@[reassoc]
theorem decreasingFiltrationSpectralSequenceLimitPageIsoGraded_hom_naturality
    {F : ℤ → Subobject K} {hF : Antitone F} {G : ℤ → Subobject L} {hG : Antitone G} (f : K ⟶ L)
    (hf : ∀ p, (G p).Factors ((F p).arrow ≫ f)) (p q : ℤ)
    (hsF : ∃ s, IsZero ((F s : CochainComplex (ModuleCat.{v} R) ℤ).X (p + q + 1)))
    (hexF : ∀ x : K.X (p + q - 1), ∃ i, x ∈ LinearMap.range ((F i).arrow.f (p + q - 1)).hom)
    (hsG : ∃ s, IsZero ((G s : CochainComplex (ModuleCat.{v} R) ℤ).X (p + q + 1)))
    (hexG : ∀ x : L.X (p + q - 1), ∃ i, x ∈ LinearMap.range ((G i).arrow.f (p + q - 1)).hom) :
    (decreasingFiltrationSpectralSequenceMap hF hG f hf).limitPageMap (p, q) ≫
        (decreasingFiltrationSpectralSequenceLimitPageIsoGraded G hG p q hsG hexG).hom =
      (decreasingFiltrationSpectralSequenceLimitPageIsoGraded F hF p q hsF hexF).hom ≫
        Abelian.SpectralObject.abutmentGradedMap
          (spectralObjectMap (filtrationFunctorMap (hF.comp fun _ _ h ↦ neg_le_neg h)
            (hG.comp fun _ _ h ↦ neg_le_neg h) f fun t ↦ hf (-t))) (-p - 1) (p + q) := by
  obtain ⟨s, hs⟩ := hsF
  obtain ⟨t, ht⟩ := hsG
  unfold decreasingFiltrationSpectralSequenceLimitPageIsoGraded
    decreasingFiltrationSpectralSequenceMap
  exact reindexMap_limitPageMap_comp_comparison_trans_hom _ _ _ (p, q)
    (by simp only [decreasingFiltrationBidegreeEquiv_apply]; lia)
    (by simp only [decreasingFiltrationBidegreeEquiv_apply]) (by lia)
    (fun n hn ↦ ⟨-s, Set.mem_singleton_iff.1 hn ▸ hasClassicalConvergenceBound_spectralObject _ _
      (isZero_X_comp_neg hs) (exists_mem_range_comp_neg hexF)⟩)
    (fun n hn ↦ ⟨-t, Set.mem_singleton_iff.1 hn ▸ hasClassicalConvergenceBound_spectralObject _ _
      (isZero_X_comp_neg ht) (exists_mem_range_comp_neg hexG)⟩)
    (by simp only [decreasingFiltrationBidegreeEquiv_apply, Set.mem_singleton_iff]; lia)

end Naturality

end CochainComplex
