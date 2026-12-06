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

end CochainComplex
