/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# The homological spectral sequence of a filtered space

Let `X : ℤ → Set Y` be an increasing family of subsets of a topological space `Y`. The spectral
sequence of the filtration of the singular chains of `Y` by those of the `X p`
(`TauCeti.filteredSpaceSpectralSequence`) is written in the indexing of
`CochainComplex.spectralSequence`: its first page is numbered `2`, and it holds the relative
homology of the step `(X (q + 1), X q)` at the position `(p, q)` with `p + q = -n`. This file writes
the same spectral sequence in the classical homological `E¹` indexing
(`TauCeti.filteredSpaceHomologicalSpectralSequence`), the reindexing
`CochainComplex.homologicalFiltrationSpectralSequence` of the filtration of the singular chains.
Its differentials are `d_r : E^r_{p,q} ⟶ E^r_{p-r,q+r-1}`, and

* **First page.** `E¹_{p,q}` is the relative singular homology `H_{p+q}(X p, X (p - 1))` of the
  `p`th step (`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso`), and it vanishes
  when `p + q < 0` (`TauCeti.isZero_filteredSpaceHomologicalSpectralSequence_page_one_X`). So the
  first index `p` is the position of the step in the filtration and `p + q` is the degree of the
  homology, and the first page is the relative homology of the steps without a shift.
* **First differential.** `d¹ : E¹_{p+1,q} ⟶ E¹_{p,q}` is the connecting map
  `H_{n+1}(X (p + 1), X p) ⟶ Hₙ(X p, X (p - 1))` of the triple `(X (p + 1), X p, X (p - 1))`
  (`TauCeti.filteredSpaceHomologicalSpectralSequence_first_page_d_eq`), which need not vanish.
* **Convergence.** When `X a = ∅` and `X b = Y`, the filtration is finite and on every late enough
  page `E^r_{p,q}` is the graded piece `F_p H_{p+q} / F_{p-1} H_{p+q}` of the filtration of
  `H_{p+q}(Y)` by the images of the homology of the `X p`
  (`TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite`). The abutment is
  identified with the homology of `Y` by `TauCeti.chainFiltrationAbutmentIso`, and the pieces of
  its filtration with these images by
  `TauCeti.range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom`.
* **Convergence to the homology of the space.** With coefficients in a module `M` over a ring, if
  `X a = ∅` and `X b = Y`, then on every page `r ≥ 1` with `p - r ≤ a` and `b ≤ p + r - 1`, the
  object `E^r_{p,q}` is the quotient `F_p H_{p+q}(Y; M) / F_{p-1} H_{p+q}(Y; M)` of the images in
  `H_{p+q}(Y; M)` of the homologies of `X p` and `X (p - 1)`
  (`TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite`, described by
  `TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite_hom`). This extends to
  every position `(p, q)` on every page `r ≥ 1` with `b - a ≤ r`
  (`TauCeti.nonempty_filteredSpaceHomologicalSpectralSequence_page_X_iso_quotient`): outside
  `a < p ≤ b` both sides vanish.
* **Naturality.** A continuous map `g : Y ⟶ Y'` carrying each `X p` into a member `X' p` of a
  filtration of `Y'` induces a morphism of homological spectral sequences
  (`TauCeti.filteredSpaceHomologicalSpectralSequenceMap`), functorial in `g`. On `E¹_{p,q}` it is
  the map `Hₙ(X p, X (p - 1)) ⟶ Hₙ(X' p, X' (p - 1))` induced by `g`, where `n = p + q`
  (`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom_naturality`), so if these maps
  are isomorphisms, the morphism of spectral sequences is an isomorphism
  (`TauCeti.isIso_filteredSpaceHomologicalSpectralSequenceMap`). A homeomorphism matching the two
  filtrations induces an isomorphism of homological spectral sequences
  (`TauCeti.filteredSpaceHomologicalSpectralSequenceIso`).

For the sublevels `X p = {f ≤ a p}` of a function, cut at the levels `a p`, the first page holds
the relative homology of the bands `(M_{a p}, M_{a (p - 1)})`, indexed by the position `p` of the
band, as in the critical-band spectral sequences of Morse and Morse–Bott functions.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, Section 2.2, the spectral sequence of a filtered
  complex in the homological indexing.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] {Y : TopCat.{w}} [HasCoproducts.{w} A] (R : A)
  {X : ℤ → Set Y} (hX : Monotone X)

/-- **The homological spectral sequence of a filtered space.** For an increasing family
`X : ℤ → Set Y` of subsets of a space `Y`, this is the spectral sequence of the filtration of the
singular chains of `Y` by those of the `X p`, in the classical homological indexing: it starts on
page `1`, its differentials are `d_r : E^r_{p,q} ⟶ E^r_{p-r,q+r-1}`, and `E¹_{p,q}` is the
relative singular homology `H_{p+q}(X p, X (p - 1))`
(`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso`). Its page `r` is page `r + 1` of
`TauCeti.filteredSpaceSpectralSequence`, reindexed along
`CochainComplex.homologicalFiltrationBidegreeEquiv`. -/
abbrev filteredSpaceHomologicalSpectralSequence :
    SpectralSequence A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  CochainComplex.homologicalFiltrationSpectralSequence _
    (monotone_chainFiltration ((singularChainComplexFunctor A).obj R) hX)

/-- **The first page of the homological spectral sequence of a filtered space.** The object
`E¹_{p,q}` is the relative singular homology `Hₙ(X p, X (p - 1))`, where `n = p + q`. The indices
`p - 1` and `p` of the pair are given as `a` and `b` together with equations, for flexibility. -/
def filteredSpaceHomologicalSpectralSequenceFirstPageXIso (p q a b : ℤ) (ha : a = p - 1)
    (hb : b = p) (n : ℕ) (hn : p + q = n) :
    ((filteredSpaceHomologicalSpectralSequence R hX).page 1).X (p, q) ≅
      (TopPair.ofInclusion (hX (by lia : a ≤ b))).singularHomology R n :=
  CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ 1 2 le_rfl rfl p q _ _ rfl
      rfl ≪≫
    filteredSpaceSpectralSequenceFirstPageXIso R hX _ a b ha (by dsimp; lia) _ rfl n
      (by dsimp; lia)

/-- `TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso` is the identification
`CochainComplex.homologicalFiltrationSpectralSequencePageXIso` of `E¹_{p,q}` with the object at
`(1 - 2p - q, p - 1)` on the first page of `TauCeti.filteredSpaceSpectralSequence`, followed by the
identification `TauCeti.filteredSpaceSpectralSequenceFirstPageXIso` of that object with relative
singular homology. -/
lemma filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom (p q a b : ℤ) (ha : a = p - 1)
    (hb : b = p) (n : ℕ) (hn : p + q = n) :
    (filteredSpaceHomologicalSpectralSequenceFirstPageXIso R hX p q a b ha hb n hn).hom =
      (CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ 1 2 le_rfl rfl p q _ _ rfl
          rfl).hom ≫
        (filteredSpaceSpectralSequenceFirstPageXIso R hX _ a b ha (by dsimp; lia) _ rfl n
          (by dsimp; lia)).hom :=
  (rfl)

/-- The first page of the homological spectral sequence of a filtered space vanishes in negative
total degree `p + q`, since there is no singular homology in negative degrees. -/
lemma isZero_filteredSpaceHomologicalSpectralSequence_page_one_X (p q : ℤ) (h : p + q < 0) :
    IsZero (((filteredSpaceHomologicalSpectralSequence R hX).page 1).X (p, q)) :=
  (isZero_filteredSpaceSpectralSequence_page_two_X R hX (1 - 2 * p - q, p - 1)
    (by dsimp; lia)).of_iso
    (CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ 1 2 le_rfl rfl p q _ _ rfl
      rfl)

/-- The first differential of `TauCeti.filteredSpaceSpectralSequence`, from `(c, k)` to
`(c + 2, k - 1)`, is the connecting map of the triple `(X (k + 1), X k, X (k - 1))`
(`TauCeti.filteredSpaceSpectralSequence_first_page_d_eq`), with all indices given together with
equations. -/
private lemma filteredSpaceSpectralSequence_first_page_d_eq_of_eq (c k c' k' a₀ a₁ a₂ : ℤ) (n : ℕ)
    (hk : k = a₁) (h₀ : a₀ = a₁ - 1) (h₂ : a₂ = a₁ + 1) (hc' : c' = c + 2) (hk' : k' = k - 1)
    (hn : c + k = -(n + 1 : ℕ)) :
    ((filteredSpaceSpectralSequence R hX).page 2).d (c, k) (c', k') =
      (filteredSpaceSpectralSequenceFirstPageXIso R hX (c, k) a₁ a₂ hk.symm (by dsimp; lia)
          (c + k) rfl (n + 1) hn).hom ≫
        (TopTriple.ofInclusions (hX (by lia : a₀ ≤ a₁))
          (hX (by lia : a₁ ≤ a₂))).singularHomologyδ R (n + 1) n ≫
          (filteredSpaceSpectralSequenceFirstPageXIso R hX (c', k') a₀ a₁ (by dsimp; lia)
            (by dsimp; lia) (c' + k') rfl n (by lia)).inv := by
  subst hk h₀ h₂ hc' hk'
  rw [filteredSpaceSpectralSequence_first_page_d_eq R hX k c n hn,
    filteredSpaceSpectralSequenceFirstPageXIso_congr R hX (c + 2, k - 1) (k - 1) k rfl (by lia)
      (c + k + 1) (c + 2 + (k - 1)) (by lia) rfl n (by lia) (by lia)]

/-- **The first differential of the homological spectral sequence of a filtered space.** Under the
identifications of the first page with relative singular homology, the differential
`d¹ : E¹_{p+1,q} ⟶ E¹_{p,q}` is the connecting map
`Hₙ₊₁(X (p + 1), X p) ⟶ Hₙ(X p, X (p - 1))` of the triple `(X (p + 1), X p, X (p - 1))`, where
`n = p + q`. -/
theorem filteredSpaceHomologicalSpectralSequence_first_page_d_eq (p q : ℤ) (n : ℕ)
    (hn : p + q = n) :
    ((filteredSpaceHomologicalSpectralSequence R hX).page 1).d (p + 1, q) (p, q) =
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIso R hX (p + 1) q p (p + 1) (by lia) rfl
          (n + 1) (by push_cast; lia)).hom ≫
        (TopTriple.ofInclusions (hX (by lia : p - 1 ≤ p))
          (hX (by lia : p ≤ p + 1))).singularHomologyδ R (n + 1) n ≫
          (filteredSpaceHomologicalSpectralSequenceFirstPageXIso R hX p q (p - 1) p rfl rfl n
            hn).inv := by
  -- Both sides are compared with the first differential of `TauCeti.filteredSpaceSpectralSequence`
  -- through the identification of the pages of the two indexings.
  have h := CochainComplex.homologicalFiltrationSpectralSequencePageXIso_hom_d _
    (monotone_chainFiltration ((singularChainComplexFunctor A).obj R) hX) 1 2 le_rfl rfl (p + 1) q
    p q
  rw [filteredSpaceSpectralSequence_first_page_d_eq_of_eq R hX _ _ _ _ (p - 1) p (p + 1) n (by lia)
    rfl rfl (by lia) (by lia) (by lia)] at h
  refine ((Iso.eq_comp_inv _).2 h.symm).trans ?_
  simp only [filteredSpaceHomologicalSpectralSequenceFirstPageXIso, Iso.trans_hom, Iso.trans_inv,
    Category.assoc]
  -- The pages of the two indexings agree only up to unfolding, so `simp` cannot reassociate the
  -- last composite and it is reassociated as a term.
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **Strong convergence of the homological spectral sequence of a finite filtration of a
space.** If `X a = ∅` and `X b` is all of `Y`, then on every page `r ≥ 1` with `p - r ≤ a` and
`b ≤ p + r - 1`, the object at `(p, q)` is the graded piece `F_p H / F_{p-1} H` of the filtration
of the abutment in total degree `p + q`, which is `H_{p+q}(Y)` by
`TauCeti.chainFiltrationAbutmentIso`; its `p`th piece is the image of `H_{p+q}(X p)`
(`TauCeti.range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom`). -/
def filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite {a b : ℤ} (ha : X a = ∅)
    (hb : X b = Set.univ) (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (hra : p - r ≤ a)
    (hrb : b ≤ p + r - 1) :
    ((filteredSpaceHomologicalSpectralSequence R hX).page r).X (p, q) ≅
      cokernel ((filteredSpaceSpectralObject R hX).abutmentFiltrationMap (p - 1) (-(p + q))) :=
  CochainComplex.homologicalFiltrationSpectralSequencePageXIsoGradedOfFinite _ _
    (singularChainFiltration_eq_bot R ha) (chainFiltration_eq_top _ hb) r hr p q hra hrb


section ImageFiltration

variable {k : Type w} [Ring k]

/-- **The homological spectral sequence of a finite filtration of a space converges to the
homology of the space.** If `X a = ∅` and `X b` is all of `Y`, then on every page `r ≥ 1` with
`p - r ≤ a` and `b ≤ p + r - 1`, the object `E^r_{p,q}` is `F_p Hₙ(Y; M) / F_{p-1} Hₙ(Y; M)`,
where `n = p + q` and `F_p Hₙ(Y; M)` is the image of the map `Hₙ(X p; M) ⟶ Hₙ(Y; M)` induced by the
inclusion; the quotient is taken inside `F_p Hₙ(Y; M)`. This is
`TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite`, with the graded piece of
the abutment written inside the homology of `Y`. -/
def filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite (M : ModuleCat.{w} k)
    (hX : Monotone X) {a b : ℤ} (ha : X a = ∅) (hb : X b = Set.univ) (r : ℤ) (hr : 1 ≤ r)
    (p q : ℤ) (hra : p - r ≤ a) (hrb : b ≤ p + r - 1) (n : ℕ) (hn : p + q = n) :
    ((filteredSpaceHomologicalSpectralSequence M hX).page r).X (p, q) ≅
      ModuleCat.of k (LinearMap.range
          (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X p)).map) M n).hom ⧸
        (LinearMap.range
            (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X (p - 1))).map) M n).hom).comap
          (LinearMap.range
            (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X p)).map) M n).hom).subtype) :=
  filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite M hX ha hb r hr p q hra hrb ≪≫
    eqToIso (by rw [hn]) ≪≫
    ModuleCat.cokernelIsoQuotientOfInjective _
      ((filteredSpaceSpectralObject M hX).abutmentFiltrationι (p - 1 + 1) (-n) ≫
        (chainFiltrationAbutmentIso ((singularChainComplexFunctor _).obj M) hX n).hom)
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
      (by rw [range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom,
        sub_add_cancel])
      (by rw [CategoryTheory.Abelian.SpectralObject.abutmentFiltrationMap_ι_assoc,
        range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom])

/-- The isomorphism `TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite` is
the composite of `TauCeti.filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite`, the
identification of the total degree `p + q` with `n`, and `ModuleCat.cokernelIsoQuotientOfInjective`,
which sends the class of an element of the abutment to the class of its image in `Hₙ(Y; M)`
(`ModuleCat.cokernel_π_cokernelIsoQuotientOfInjective_hom`). Its body is not exposed, so other
modules need this lemma. -/
lemma filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite_hom (M : ModuleCat.{w} k)
    (hX : Monotone X) {a b : ℤ} (ha : X a = ∅) (hb : X b = Set.univ) (r : ℤ) (hr : 1 ≤ r)
    (p q : ℤ) (hra : p - r ≤ a) (hrb : b ≤ p + r - 1) (n : ℕ) (hn : p + q = n) :
    (filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite M hX ha hb r hr p q hra hrb n
        hn).hom =
      (filteredSpaceHomologicalSpectralSequencePageXIsoGradedOfFinite M hX ha hb r hr p q hra
          hrb).hom ≫ eqToHom (by rw [hn]) ≫
        (ModuleCat.cokernelIsoQuotientOfInjective
          ((filteredSpaceSpectralObject M hX).abutmentFiltrationMap (p - 1) (-n))
          ((filteredSpaceSpectralObject M hX).abutmentFiltrationι (p - 1 + 1) (-n) ≫
            (chainFiltrationAbutmentIso ((singularChainComplexFunctor _).obj M) hX n).hom)
          ((ModuleCat.mono_iff_injective _).1 inferInstance)
          (by rw [range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom,
            sub_add_cancel])
          (by rw [CategoryTheory.Abelian.SpectralObject.abutmentFiltrationMap_ι_assoc,
            range_filteredSpaceAbutmentFiltrationι_comp_chainFiltrationAbutmentIso_hom])).hom := by
  simp only [filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite, Iso.trans_hom]
  -- `simp` leaves the inner composite of `eqToIso` with the quotient isomorphism folded; its `hom`
  -- is the composite of the `hom`s by definition.
  rfl

/-- **Finite convergence of the homological spectral sequence of a filtered space, on one page for
all positions.** If `X a = ∅` and `X b` is all of `Y`, then on every page `r ≥ 1` with
`b - a ≤ r`, every object `E^r_{p,q}` is `F_p Hₙ(Y; M) / F_{p-1} Hₙ(Y; M)`, where `n = p + q` and
`F_p Hₙ(Y; M)` is the image of the map `Hₙ(X p; M) ⟶ Hₙ(Y; M)` induced by the inclusion; the
quotient is taken inside `F_p Hₙ(Y; M)`. Outside `a < p ≤ b` both sides vanish, since then
`X (p - 1) = X p`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_X_iso_quotient
    (M : ModuleCat.{w} k) (hX : Monotone X) {a b : ℤ} (ha : X a = ∅) (hb : X b = Set.univ)
    {r : ℤ} (hr : 1 ≤ r) (hrab : b - a ≤ r) (p q : ℤ) (n : ℕ) (hn : p + q = n) :
    Nonempty (((filteredSpaceHomologicalSpectralSequence M hX).page r).X (p, q) ≅
      ModuleCat.of k (LinearMap.range
          (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X p)).map) M n).hom ⧸
        (LinearMap.range
            (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X (p - 1))).map) M n).hom).comap
          (LinearMap.range (SSet.homologyMap
            (TopCat.toSSet.map (TopPair.ofSubset (X p)).map) M n).hom).subtype)) := by
  by_cases hp : a < p ∧ p ≤ b
  · exact ⟨filteredSpaceHomologicalSpectralSequencePageXIsoQuotientOfFinite M hX ha hb r hr p q
      (by lia) (by lia) n hn⟩
  -- Otherwise `X (p - 1)` and `X p` are both empty or both all of `Y`, and both sides vanish.
  have hX' : X (p - 1) = X p := by
    rcases not_and_or.1 hp with hp | hp
    · rw [Set.subset_empty_iff.1 ((hX (by lia : p - 1 ≤ a)).trans ha.subset),
        Set.subset_empty_iff.1 ((hX (not_lt.1 hp)).trans ha.subset)]
    · rw [Set.univ_subset_iff.1 (hb.symm.subset.trans (hX (by lia : b ≤ p - 1))),
        Set.univ_subset_iff.1 (hb.symm.subset.trans (hX (by lia : b ≤ p)))]
  refine ⟨IsZero.iso ?_ ?_⟩
  · refine (filteredSpaceHomologicalSpectralSequence M hX).isZero_page_X_of_le le_rfl ?_ r hr
    refine IsZero.of_iso ?_
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIso M hX p q (p - 1) p rfl rfl n hn)
    exact (TopPair.isZero_singularHomology_ofInclusion_congr _ _ (subset_refl (X p)) rfl hX' n).2
      (TopPair.isZero_singularHomology_ofInclusion_self _ (X p) n)
  · rw [hX', Submodule.comap_subtype_self]
    exact ModuleCat.isZero_of_subsingleton _

end ImageFiltration

section Naturality

variable {Y' Y'' : TopCat.{w}} {X' : ℤ → Set Y'} (hX' : Monotone X') {X'' : ℤ → Set Y''}
  (hX'' : Monotone X'') (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q))

include g hg in
/-- **The morphism of homological spectral sequences induced by a map of filtered spaces.** A
continuous map `g : Y ⟶ Y'` carrying each `X p` into `X' p` induces a morphism from the homological
spectral sequence of the filtration of `Y` by the `X p` to that of the filtration of `Y'` by the
`X' p`. On the first page it is the map induced by `g` on the relative singular homology of the
steps (`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom_naturality`). -/
def filteredSpaceHomologicalSpectralSequenceMap :
    filteredSpaceHomologicalSpectralSequence R hX ⟶
      filteredSpaceHomologicalSpectralSequence R hX' :=
  CochainComplex.homologicalFiltrationSpectralSequenceMap _ _ _
    (factors_chainFiltration (𝟙 ((singularChainComplexFunctor A).obj R)) g hg)

include g hg in
/-- `TauCeti.filteredSpaceHomologicalSpectralSequenceMap` is the morphism of homological spectral
sequences of the chain map induced by `g` on singular chains. -/
lemma filteredSpaceHomologicalSpectralSequenceMap_def :
    filteredSpaceHomologicalSpectralSequenceMap R hX hX' g hg =
      CochainComplex.homologicalFiltrationSpectralSequenceMap _ _ _
        (factors_chainFiltration (𝟙 ((singularChainComplexFunctor A).obj R)) g hg) :=
  (rfl)

/-- The identity of a filtered space induces the identity of its homological spectral sequence. -/
@[simp]
lemma filteredSpaceHomologicalSpectralSequenceMap_id
    (h : ∀ q, Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    filteredSpaceHomologicalSpectralSequenceMap R hX hX (𝟙 Y) h = 𝟙 _ := by
  refine (CochainComplex.homologicalFiltrationSpectralSequenceMap_congr (f' := 𝟙 _) ?_ _).trans
    (CochainComplex.homologicalFiltrationSpectralSequenceMap_id _)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
    HomologicalComplex.extendMap_id]

/-- A composite of maps of filtered spaces induces the composite of the morphisms of homological
spectral sequences. -/
@[reassoc]
lemma filteredSpaceHomologicalSpectralSequenceMap_comp (g' : Y' ⟶ Y'')
    (hg' : ∀ q, Set.MapsTo g' (X' q) (X'' q)) (hgg' : ∀ q, Set.MapsTo (g ≫ g') (X q) (X'' q)) :
    filteredSpaceHomologicalSpectralSequenceMap R hX hX'' (g ≫ g') hgg' =
      filteredSpaceHomologicalSpectralSequenceMap R hX hX' g hg ≫
        filteredSpaceHomologicalSpectralSequenceMap R hX' hX'' g' hg' := by
  refine (CochainComplex.homologicalFiltrationSpectralSequenceMap_congr ?_ _).trans
    (CochainComplex.homologicalFiltrationSpectralSequenceMap_comp _ _
      (factors_chainFiltration (𝟙 ((singularChainComplexFunctor A).obj R)) g hg)
      (factors_chainFiltration (𝟙 ((singularChainComplexFunctor A).obj R)) g' hg') _)
  simp only [CategoryTheory.Functor.map_comp, NatTrans.id_app, Category.comp_id,
    HomologicalComplex.extendMap_comp]

/-- **The morphism of homological spectral sequences of a map of filtered spaces on the first
page.** Let `g : Y ⟶ Y'` carry each `X p` into `X' p`. Under the identifications of the first pages
with relative singular homology (`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIso`),
the morphism of homological spectral sequences induced by `g` is, at `(p, q)`, the map
`Hₙ(X p, X (p - 1)) ⟶ Hₙ(X' p, X' (p - 1))` induced by `g`, where `n = p + q`. -/
@[reassoc]
theorem filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom_naturality (p q a b : ℤ)
    (ha : a = p - 1) (hb : b = p) (n : ℕ) (hn : p + q = n) :
    ((filteredSpaceHomologicalSpectralSequenceMap R hX hX' g hg).hom 1 le_rfl).f (p, q) ≫
        (filteredSpaceHomologicalSpectralSequenceFirstPageXIso R hX' p q a b ha hb n hn).hom =
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIso R hX p q a b ha hb n hn).hom ≫
        TopPair.singularHomologyMap (filteredSpaceStepMap hX hX' g hg (by lia)) R n := by
  rw [filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom,
    filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom,
    filteredSpaceHomologicalSpectralSequenceMap_def,
    CochainComplex.homologicalFiltrationSpectralSequencePageXIso_hom_naturality_assoc,
    Category.assoc]
  -- The morphism of spectral sequences on the right is `TauCeti.filteredSpaceSpectralSequenceMap`,
  -- whose first page is the map of pairs.
  have h := filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality R hX hX' g hg
    (1 - 2 * p - q, p - 1) a b ha (by dsimp; lia) _ rfl n (by dsimp; lia)
  rw [filteredSpaceSpectralSequenceMap_def, chainFiltrationMap_def] at h
  exact congrArg (_ ≫ ·) h

/-- **The comparison theorem for maps of filtered spaces, in homological indexing.** If a map
`g : Y ⟶ Y'` carrying each `X p` into `X' p` induces isomorphisms
`Hₙ(X p, X (p - 1)) ≅ Hₙ(X' p, X' (p - 1))` for every `p` and `n`, then the induced morphism of
homological spectral sequences is an isomorphism of spectral sequences, so in particular an
isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_filteredSpaceHomologicalSpectralSequenceMap
    (h : ∀ (p : ℤ) (n : ℕ), IsIso (TopPair.singularHomologyMap
      (filteredSpaceStepMap hX hX' g hg (by lia : p - 1 ≤ p)) R n)) :
    IsIso (filteredSpaceHomologicalSpectralSequenceMap R hX hX' g hg) := by
  refine SpectralSequence.Hom.isIso_of_isIso_hom_f _ fun ⟨p, q⟩ ↦ ?_
  rcases lt_or_ge (p + q) 0 with hneg | hnn
  · exact (isZero_filteredSpaceHomologicalSpectralSequence_page_one_X R hX p q hneg).isIso
      (isZero_filteredSpaceHomologicalSpectralSequence_page_one_X R hX' p q hneg) _
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnn
  have e := filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom_naturality R hX hX' g hg p q
    (p - 1) p rfl rfl n hn
  rw [← Iso.eq_comp_inv] at e
  have := h p n
  rw [e]
  infer_instance

/-- **A homeomorphism of filtered spaces induces an isomorphism of homological spectral
sequences.** If an isomorphism `e : Y ≅ Y'` in `TopCat` carries each `X p` into `X' p` and its
inverse carries each `X' p` into `X p`, the morphisms of homological spectral sequences induced by
`e` and by its inverse are inverse to each other. -/
def filteredSpaceHomologicalSpectralSequenceIso (e : Y ≅ Y')
    (he : ∀ q, Set.MapsTo e.hom (X q) (X' q)) (he' : ∀ q, Set.MapsTo e.inv (X' q) (X q)) :
    filteredSpaceHomologicalSpectralSequence R hX ≅
      filteredSpaceHomologicalSpectralSequence R hX' where
  hom := filteredSpaceHomologicalSpectralSequenceMap R hX hX' e.hom he
  inv := filteredSpaceHomologicalSpectralSequenceMap R hX' hX e.inv he'
  hom_inv_id := by
    rw [← filteredSpaceHomologicalSpectralSequenceMap_comp R hX hX' hX _ he _ he'
      fun q ↦ (he' q).comp (he q)]
    -- The composite `e.hom ≫ e.inv` is the identity, up to the proof that it preserves `X`.
    simp only [Iso.hom_inv_id, filteredSpaceHomologicalSpectralSequenceMap_id]
  inv_hom_id := by
    rw [← filteredSpaceHomologicalSpectralSequenceMap_comp R hX' hX hX' _ he' _ he
      fun q ↦ (he q).comp (he' q)]
    simp only [Iso.inv_hom_id, filteredSpaceHomologicalSpectralSequenceMap_id]

/-- The isomorphism of homological spectral sequences of a homeomorphism of filtered spaces is the
morphism induced by the homeomorphism. -/
@[simp]
lemma filteredSpaceHomologicalSpectralSequenceIso_hom (e : Y ≅ Y')
    (he : ∀ q, Set.MapsTo e.hom (X q) (X' q)) (he' : ∀ q, Set.MapsTo e.inv (X' q) (X q)) :
    (filteredSpaceHomologicalSpectralSequenceIso R hX hX' e he he').hom =
      filteredSpaceHomologicalSpectralSequenceMap R hX hX' e.hom he :=
  (rfl)

/-- The inverse of the isomorphism of homological spectral sequences of a homeomorphism of filtered
spaces is the morphism induced by the inverse homeomorphism. -/
@[simp]
lemma filteredSpaceHomologicalSpectralSequenceIso_inv (e : Y ≅ Y')
    (he : ∀ q, Set.MapsTo e.hom (X q) (X' q)) (he' : ∀ q, Set.MapsTo e.inv (X' q) (X q)) :
    (filteredSpaceHomologicalSpectralSequenceIso R hX hX' e he he').inv =
      filteredSpaceHomologicalSpectralSequenceMap R hX' hX e.inv he' :=
  (rfl)

end Naturality

end TauCeti
