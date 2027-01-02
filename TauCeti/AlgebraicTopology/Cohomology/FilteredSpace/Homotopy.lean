/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Basic
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Homotopy
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# Homotopy invariance of the cohomology spectral sequence of a filtered space

Let `X : ℤ → Set Y` and `X' : ℤ → Set Y'` be filtrations of two spaces, and let `H` be a homotopy
between maps `g₀ g₁ : Y ⟶ Y'` which carries `X q` into `X' (q + s)` at every time, for a fixed
integer `s`. The cochain homotopy that `H` induces between the pullbacks of singular cochains
(`TopCat.Homotopy.singularCochainComplexMap`) carries the cochains vanishing on `X' (q + s)` to
cochains vanishing on `X q`
(`TopCat.Homotopy.isFiltered_extend_singularCochainComplexMap`): on relative cochains it is the
cochain homotopy of `H`, regarded as a homotopy of maps of pairs `(Y, X q) ⟶ (Y', X' (q + s))`.

So if `g₀` and `g₁` preserve the filtrations, they induce the same map on the pages `E_r` with
`r ≥ s + 1` of the cohomology spectral sequences of the filtered spaces
(`TauCeti.filteredSpaceCohomologySpectralSequenceMap_hom_eq_of_homotopy`). For `s = 0`, a homotopy
through maps of filtered spaces, this is an equality of morphisms of spectral sequences
(`TauCeti.filteredSpaceCohomologySpectralSequenceMap_eq_of_homotopy`). For `s = 1`, the case of a
homotopy between cellular maps that raises the skeleta by one, the maps agree from `E₂` on.

Consequently a homotopy equivalence of filtered spaces whose two homotopies raise the filtrations
by at most `s` induces isomorphisms on the pages `E_r` with `r ≥ s + 1`
(`TauCeti.isIso_filteredSpaceCohomologySpectralSequenceMap_hom_of_homotopy`), and an isomorphism
of spectral sequences when the homotopies preserve the filtrations
(`TauCeti.isIso_filteredSpaceCohomologySpectralSequenceMap_of_homotopy`).

This is the cohomological counterpart of
`TauCeti.AlgebraicTopology.Singular.FilteredSpace.Homotopy`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1, the homotopy
  invariance of singular cohomology.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Theorem 5.2, the naturality of the spectral sequence of a filtered space.
-/

public section

open CategoryTheory Limits HomologicalComplex Set

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C) {Y Y' : TopCat.{w}} {g₀ g₁ : Y ⟶ Y'} {X : ℤ → Set Y}
  {X' : ℤ → Set Y'}

namespace TopCat.Homotopy

/-- **The singular cochain homotopy of a filtration-raising homotopy is filtered.** Let `H` be a
homotopy between maps `g₀ g₁ : Y ⟶ Y'` which carries `X q` into `X' (q + s)` at every time, for
every `q`. Then the cochain homotopy that `H` induces between the pullbacks along `g₀` and `g₁`,
reindexed along `ℕ ⊆ ℤ`, carries the cochains of `Y'` vanishing on `X' (q + s)` to cochains of `Y`
vanishing on `X q`. -/
theorem isFiltered_extend_singularCochainComplexMap (H : TopCat.Homotopy g₀ g₁) (s : ℤ)
    (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X' (q + s)) :
    ((H.singularCochainComplexMap R k M).extend ComplexShape.embeddingUpNat).IsFiltered
      (fun q ↦ TauCeti.singularCochainFiltration R k M X' (q + s))
      (TauCeti.singularCochainFiltration R k M X) := by
  refine Homotopy.isFiltered_iff.2 fun q i j ↦ ?_
  -- `H` as a homotopy of maps of pairs `(Y, X q) ⟶ (Y', X' (q + s))`, and the compatibility of its
  -- relative chain homotopy with the quotient maps, to which `Hom(-, M)` is applied.
  let K := TopPair.ofSubsetHomotopy H (hH q)
  have h : (TauCeti.singularCochainFiltrationι R k M X' (q + s)).f i ≫
        ((H.singularCochainComplexMap R k M).extend ComplexShape.embeddingUpNat).hom i j =
      ((K.singularCochainComplexMap R k M).extend ComplexShape.embeddingUpNat).hom i j ≫
        (TauCeti.singularCochainFiltrationι R k M X q).f j := by
    rw [TauCeti.singularCochainFiltrationι_def, TauCeti.singularCochainFiltrationι_def]
    refine Homotopy.extend_hom_comm _ _ _ _ _ (fun a b ↦ ?_) i j
    -- The homotopy of ambient spaces of `K` is `H`.
    have hK := TopCat.Homotopy.toSSet_chainComplexMap_hom_eq R (TopPair.ofSubsetMap_fst _ _)
      (TopPair.ofSubsetMap_fst _ _) K.fst H (TopPair.ofSubsetHomotopy_fst_apply H (hH q))
    -- Both sides are precomposition with a component of a chain homotopy and a quotient map.
    ext x
    -- `TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply` rewrites a ConcreteCategory.hom
    -- application, whereas ext exposes ModuleCat.Hom.hom' here. Composing the equalities as terms
    -- lets unification unfold the quotient precompositions.
    refine (H.singularCochainComplexMap_hom_apply R k M a b _).trans <|
      Eq.trans ?_ (congrArg (((TopPair.ofSubset (X q)).singularChainComplexπ R).f b ≫ ·)
        (K.singularCochainComplexMap_hom_apply R k M a b x)).symm
    rw [← hK]
    exact (Category.assoc _ _ _).symm.trans (K.singularChainComplexMap_hom_assoc R b a x).symm
  refine ⟨(TauCeti.singularCochainFiltrationIso R k M X' (q + s)).hom.f i ≫
    ((K.singularCochainComplexMap R k M).extend ComplexShape.embeddingUpNat).hom i j ≫
      (TauCeti.singularCochainFiltrationIso R k M X q).inv.f j, ?_⟩
  simpa [← TauCeti.singularCochainFiltrationIso_hom_comp_singularCochainFiltrationι] using
    congrArg ((TauCeti.singularCochainFiltrationIso R k M X' (q + s)).hom.f i ≫ ·) h.symm

end TopCat.Homotopy

namespace TauCeti

variable (hX : Monotone X) (hX' : Monotone X')

/-- **Homotopies raising the filtration by `s` induce equal maps from page `s + 1` on.** Let
`g₀ g₁ : Y ⟶ Y'` carry each `X q` into `X' q`, and let `H` be a homotopy between them which carries
each `X q` into `X' (q + s)` at every time. Then `g₀` and `g₁` induce the same map on every page
`E_r` with `r ≥ s + 1` of the cohomology spectral sequences of the filtered spaces. For `s = 0`
these are all pages, and for `s = 1` the pages from `E₂` on. -/
theorem filteredSpaceCohomologySpectralSequenceMap_hom_eq_of_homotopy (H : TopCat.Homotopy g₀ g₁)
    (hg₀ : ∀ q, MapsTo g₀ (X q) (X' q)) (hg₁ : ∀ q, MapsTo g₁ (X q) (X' q)) (s : ℤ)
    (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X' (q + s)) (r : ℤ) (hr : 1 ≤ r) (hsr : s + 1 ≤ r) :
    (filteredSpaceCohomologySpectralSequenceMap R k M g₀ hg₀ hX hX').hom r hr =
      (filteredSpaceCohomologySpectralSequenceMap R k M g₁ hg₁ hX hX').hom r hr := by
  -- The filtrations indexed by `t = -p`, in which the homotopy raises the filtration by `s`.
  have hh : ((H.singularCochainComplexMap R k M).extend ComplexShape.embeddingUpNat).IsFiltered
      (fun t ↦ singularCochainFiltration R k M X' (-t - 1))
      (fun t ↦ singularCochainFiltration R k M X (-(t + s) - 1)) :=
    Homotopy.isFiltered_iff.2 fun t i j ↦ by
      have h := Homotopy.isFiltered_iff.1
        (H.isFiltered_extend_singularCochainComplexMap R k M s hH) (-(t + s) - 1) i j
      rwa [show -(t + s) - 1 + s = -t - 1 by lia] at h
  ext ⟨p, q⟩ : 1
  rw [← cancel_mono (CochainComplex.decreasingFiltrationSpectralSequencePageXIso _
      (antitone_singularCochainFiltration_sub_one R k M hX) r (r + 1) hr rfl p q _ _ rfl rfl).hom,
    filteredSpaceCohomologySpectralSequenceMap_hom_f_comp_pageXIso_hom,
    filteredSpaceCohomologySpectralSequenceMap_hom_f_comp_pageXIso_hom,
    CochainComplex.spectralSequenceMap_filtrationFunctorMap_hom_eq_of_homotopy _ s hh (r + 1)
      (by lia) (by lia)]

/-- **Maps homotopic through filtration-preserving homotopies induce the same morphism of
cohomology spectral sequences.** If `H` is a homotopy between maps `g₀ g₁ : Y ⟶ Y'` which carries
each `X q` into `X' q` at every time, then `g₀` and `g₁` induce the same morphism from the
cohomology spectral sequence of the filtration of `Y'` by the `X' q` to that of the filtration of
`Y` by the `X q`, on every page. -/
theorem filteredSpaceCohomologySpectralSequenceMap_eq_of_homotopy (H : TopCat.Homotopy g₀ g₁)
    (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X' q) (hg₀ : ∀ q, MapsTo g₀ (X q) (X' q))
    (hg₁ : ∀ q, MapsTo g₁ (X q) (X' q)) :
    filteredSpaceCohomologySpectralSequenceMap R k M g₀ hg₀ hX hX' =
      filteredSpaceCohomologySpectralSequenceMap R k M g₁ hg₁ hX hX' :=
  SpectralSequence.hom_ext fun r hr ↦
    filteredSpaceCohomologySpectralSequenceMap_hom_eq_of_homotopy R k M hX hX' H hg₀ hg₁ 0
      (by simpa only [add_zero] using hH) r hr (by lia)

/-- If `g ≫ g'` is homotopic to the identity through a homotopy raising the filtration by at most
`s`, then on every page `E_r` with `r ≥ s + 1` the map induced by `g'` followed by that induced by
`g` is the identity. -/
private lemma filteredSpaceCohomologySpectralSequenceMap_comp_hom_eq_id {g : Y ⟶ Y'} {g' : Y' ⟶ Y}
    (hg : ∀ q, MapsTo g (X q) (X' q)) (hg' : ∀ q, MapsTo g' (X' q) (X q)) (s : ℤ)
    (H : TopCat.Homotopy (g ≫ g') (𝟙 Y)) (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X (q + s)) (r : ℤ)
    (hr : 1 ≤ r) (hsr : s + 1 ≤ r) :
    (filteredSpaceCohomologySpectralSequenceMap R k M g' hg' hX' hX).hom r hr ≫
      (filteredSpaceCohomologySpectralSequenceMap R k M g hg hX hX').hom r hr = 𝟙 _ := by
  rw [← SpectralSequence.comp_hom _ _ r hr,
    ← filteredSpaceCohomologySpectralSequenceMap_comp R k M g hg hX hX' hX g' hg'
      fun q ↦ (hg' q).comp (hg q),
    filteredSpaceCohomologySpectralSequenceMap_hom_eq_of_homotopy R k M hX hX H _
      (fun q ↦ by rw [TopCat.coe_id]; exact mapsTo_id _) s hH r hr hsr,
    filteredSpaceCohomologySpectralSequenceMap_id, SpectralSequence.id_hom _ r hr]

variable (g : Y ⟶ Y') (hg : ∀ q, MapsTo g (X q) (X' q)) (g' : Y' ⟶ Y)
  (hg' : ∀ q, MapsTo g' (X' q) (X q)) (H : TopCat.Homotopy (g ≫ g') (𝟙 Y))
  (H' : TopCat.Homotopy (g' ≫ g) (𝟙 Y'))

include hg' in
/-- **A homotopy equivalence raising the filtrations by `s` induces isomorphisms from page `s + 1`
on.** If `g : Y ⟶ Y'` carries each `X q` into `X' q`, `g' : Y' ⟶ Y` carries each `X' q` into `X q`,
and the composites `g ≫ g'` and `g' ≫ g` are homotopic to the identities through homotopies which
raise the filtrations by at most `s`, then `g` induces an isomorphism on every page `E_r` with
`r ≥ s + 1` of the cohomology spectral sequences of the filtered spaces. -/
theorem isIso_filteredSpaceCohomologySpectralSequenceMap_hom_of_homotopy (s : ℤ)
    (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X (q + s))
    (hH' : ∀ q τ x, x ∈ X' q → H' (τ, x) ∈ X' (q + s)) (r : ℤ) (hr : 1 ≤ r) (hsr : s + 1 ≤ r) :
    IsIso ((filteredSpaceCohomologySpectralSequenceMap R k M g hg hX hX').hom r hr) :=
  ⟨(filteredSpaceCohomologySpectralSequenceMap R k M g' hg' hX' hX).hom r hr,
    filteredSpaceCohomologySpectralSequenceMap_comp_hom_eq_id R k M hX' hX hg' hg s H' hH' r hr hsr,
    filteredSpaceCohomologySpectralSequenceMap_comp_hom_eq_id R k M hX hX' hg hg' s H hH r hr hsr⟩

include hg' in
/-- **A homotopy equivalence of filtered spaces through filtration-preserving homotopies induces
an isomorphism of cohomology spectral sequences.** If `g : Y ⟶ Y'` carries each `X q` into `X' q`,
`g' : Y' ⟶ Y` carries each `X' q` into `X q`, and the composites `g ≫ g'` and `g' ≫ g` are
homotopic to the identities through homotopies which keep each `X q`, respectively each `X' q`,
inside itself at every time, then `g` induces an isomorphism of cohomology spectral sequences. -/
theorem isIso_filteredSpaceCohomologySpectralSequenceMap_of_homotopy
    (hH : ∀ q τ x, x ∈ X q → H (τ, x) ∈ X q) (hH' : ∀ q τ x, x ∈ X' q → H' (τ, x) ∈ X' q) :
    IsIso (filteredSpaceCohomologySpectralSequenceMap R k M g hg hX hX') :=
  have := isIso_filteredSpaceCohomologySpectralSequenceMap_hom_of_homotopy R k M hX hX' g hg g'
    hg' H H' 0 (by simpa only [add_zero] using hH) (by simpa only [add_zero] using hH') 1 le_rfl
    (by lia)
  SpectralSequence.Hom.isIso_of_isIso_hom_f _ fun _ ↦ inferInstance

end TauCeti
