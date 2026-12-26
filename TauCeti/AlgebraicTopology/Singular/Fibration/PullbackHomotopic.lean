/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.ShiftedFactorization
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence.Prod
import TauCeti.CategoryTheory.EpiMono
import TauCeti.Topology.UnitInterval.Contractible

/-!
# Pullbacks of a Serre fibration along homotopic maps, and their spectral sequences

Let `p' : E' ⟶ B'` be a Serre fibration, `X` a space with an increasing family of subsets `S q`, and
`g₀ g₁ : X ⟶ B'` homotopic maps. Filter the total spaces `E₀` and `E₁` of the pullbacks of `p'`
along `g₀` and `g₁` by the preimages of the `S q`. This file compares the spectral sequences of
these filtered spaces, for singular homology with coefficients in any module in the universe of the
spaces, and uses the comparison to study pullbacks of `p'` along homotopy equivalences.

A homotopy `H` from `g₀` to `g₁` gives an isomorphism between the two spectral objects
(`TauCeti.TopCat.pullbackSpectralObjectIsoOfHomotopy`), hence between the spectral sequences on
every page. It is obtained from the pullback `P` of `p'` along `H`, filtered by the preimages of the
`S q × I`: the inclusions `E₀ ⟶ P ⟵ E₁` over the two ends of the cylinder are weak homotopy
equivalences on every piece of the filtrations. No fibre homotopy equivalence between `E₀` and `E₁`
is constructed; for Serre fibrations there need not be one, since they lift homotopies only from CW
complexes, and the total spaces are arbitrary.

Now let `B'` be filtered as well, by subsets `S' q`, with `g₀` and `g₁` preserving the filtrations
and `H` carrying `S q` into `S' (q + s)`. The projection `P ⟶ E'` raises the filtrations by `s`, so
the isomorphism commutes with the maps to the spectral sequence of `E'` on the pages `r ≥ s + 2`
(`TauCeti.TopCat.spectralSequenceMap_pullbackSpectralObjectIsoOfHomotopy_hom_comp`), by
`CochainComplex.comp_spectralSequenceMap_filtrationFunctorMap_hom_eq`. On the abutments it always
does (`TauCeti.TopCat.chainFiltrationAbutmentIso_hom_naturality_of_homotopy`).

The main consequence is the **base change theorem**
`TauCeti.TopCat.isIso_filteredSpaceSpectralSequenceMap_hom_of_isPullback`: if `E` is the pullback of
`E'` along a filtered map `g : B ⟶ B'` with a filtered homotopy inverse, both homotopies raising the
filtrations by at most `s`, then `E ⟶ E'` induces an isomorphism on the pages `r ≥ s + 2`. For
skeletal filtrations and cellular maps `s = 1`, and this is an isomorphism from the classical second
page on.

## Main declarations

* `TauCeti.TopCat.pullbackSpectralObjectIsoOfHomotopy`: the isomorphism of spectral objects of the
  pullbacks along homotopic maps.
* `TauCeti.TopCat.isIso_filteredSpaceSpectralSequenceMap_hom_of_isPullback`: the base change
  theorem.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1 (the Leray–Serre spectral sequence and its naturality).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.3, Proposition 4.62 (pullbacks of a fibration along homotopic maps).
-/

public section

noncomputable section

open CategoryTheory Limits Set AlgebraicTopology unitInterval
open Abelian.SpectralObject (coreE₂Cohomological spectralSequenceMap)

universe w v u

namespace TopCat.Homotopy

open CartesianMonoidalCategory (lift)
open scoped MonoidalCategory

variable {E' X B' : TopCat.{u}} {p' : E' ⟶ B'} {g₀ g₁ g : X ⟶ B'}
  (H : TopCat.Homotopy g₀ g₁)

variable {S : ℤ → Set X} (hS : Monotone S)

/-- The filtration of the pullback along a homotopy by the preimages of the cylinders on the
`S q`. -/
abbrev cylinderPreimage (p' : E' ⟶ B') (S : ℤ → Set X) (q : ℤ) :
    Set (_root_.TopCat.of {z : ↑(X ⊗ _root_.TopCat.I.{u}) × E' // H.h z.1 = p' z.2}) :=
  _root_.TopCat.pullbackFst H.h p' ⁻¹' (Prod.fst ⁻¹' S q)

include hS in
/-- The pullback filtration increases with the filtration of the base. -/
lemma monotone_cylinderPreimage : Monotone (H.cylinderPreimage p' S) :=
  Set.monotone_preimage.comp (Set.monotone_preimage.comp hS)

/-- The inclusion of a slice into the pullback along a homotopy preserves the filtrations. -/
lemma mapsTo_pullbackSlice {E : _root_.TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ X}
    (sq : IsPullback f p p' g) (t : _root_.TopCat.I.{u})
    (ht : lift (𝟙 X) (_root_.TopCat.const t) ≫ H.h = g) (q : ℤ) :
    MapsTo (H.pullbackSlice sq t ht) (p ⁻¹' S q) (H.cylinderPreimage p' S q) := by
  intro x hx
  rw [cylinderPreimage, Set.mem_preimage, TopCat.pullbackFst_apply, H.coe_pullbackSlice_apply]
  exact hx

end TopCat.Homotopy

namespace TauCeti.TopCat

section Homotopy

variable {A : Type w} [Ring A] (M : ModuleCat.{u} A) {E₀ E₁ E' X B' : _root_.TopCat.{u}}
  {p₀ : E₀ ⟶ X} {p₁ : E₁ ⟶ X} {p' : E' ⟶ B'} {f₀ : E₀ ⟶ E'} {f₁ : E₁ ⟶ E'} {g₀ g₁ g : X ⟶ B'}

open CartesianMonoidalCategory (lift)
open scoped MonoidalCategory

variable (H : _root_.TopCat.Homotopy g₀ g₁)

variable {S : ℤ → Set X} (hS : Monotone S)

private lemma isWeakHomotopyEquivalence_restrict_pullbackSlice (hp' : serreFibrations p')
    {E : _root_.TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ X}
    (sq : IsPullback f p p' g) (t : _root_.TopCat.I.{u})
    (ht : lift (𝟙 X) (_root_.TopCat.const t) ≫ H.h = g) (q : ℤ) :
    (⟨(H.mapsTo_pullbackSlice (S := S) sq t ht q).restrict,
      (H.pullbackSlice sq t ht).hom.continuous.restrict (H.mapsTo_pullbackSlice sq t ht q)⟩ :
        C(p ⁻¹' S q, H.cylinderPreimage p' S q)).IsWeakHomotopyEquivalence := by
  let : ContractibleSpace _root_.TopCat.I.{u} := _root_.TopCat.I.homeomorph.contractibleSpace
  -- The cartesian lift sends x to (x, t), so restricting it to S q gives precisely
  -- the subtype map restrict_prodMk used below.
  exact (H.isPullback_pullbackSlice sq t ht).isWeakHomotopyEquivalence_restrict_preimage
    (mem_serreFibrations_pullbackFst hp' H.h) (fun _ hx ↦ hx)
    (ContinuousMap.isWeakHomotopyEquivalence_restrict_prodMk (S q) t)

variable (hp' : serreFibrations p') (sq₀ : IsPullback f₀ p₀ p' g₀) (sq₁ : IsPullback f₁ p₁ p' g₁)

/-- **The spectral objects of pullbacks of a Serre fibration along homotopic maps are isomorphic.**
Let `p' : E' ⟶ B'` be a Serre fibration and `H` a homotopy between maps `g₀ g₁ : X ⟶ B'`, and let
`p₀ : E₀ ⟶ X` and `p₁ : E₁ ⟶ X` be pullbacks of `p'` along `g₀` and `g₁`. For every increasing
family `S` of subsets of `X`, this is an isomorphism between the spectral objects of `E₀` and `E₁`
filtered by the preimages of the `S q`. It is induced by the inclusions of `E₀` and `E₁` into the
pullback of `p'` along `H.h`, which are weak homotopy equivalences on every piece of the
filtrations. -/
def pullbackSpectralObjectIsoOfHomotopy :
    filteredSpaceSpectralObject M ((Set.monotone_preimage (f := p₀)).comp hS) ≅
      filteredSpaceSpectralObject M ((Set.monotone_preimage (f := p₁)).comp hS) :=
  have := isIso_spectralObjectMap_chainFiltrationMap_of_isWeakHomotopyEquivalence M
    (Set.monotone_preimage.comp hS) (H.monotone_cylinderPreimage hS) (H.mapsTo_pullbackSlice _ _ _)
    (H.isWeakHomotopyEquivalence_pullbackSlice hp' sq₀ 0 H.ι₀_h)
    (isWeakHomotopyEquivalence_restrict_pullbackSlice H hp' sq₀ 0 _)
  have := isIso_spectralObjectMap_chainFiltrationMap_of_isWeakHomotopyEquivalence M
    (Set.monotone_preimage.comp hS) (H.monotone_cylinderPreimage hS) (H.mapsTo_pullbackSlice _ _ _)
    (H.isWeakHomotopyEquivalence_pullbackSlice hp' sq₁ 1 H.ι₁_h)
    (isWeakHomotopyEquivalence_restrict_pullbackSlice H hp' sq₁ 1 _)
  asIso (CochainComplex.spectralObjectMap (chainFiltrationMap
      (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M)) _ (H.monotone_cylinderPreimage hS)
      (H.pullbackSlice sq₀ 0 H.ι₀_h) (H.mapsTo_pullbackSlice _ _ _))) ≪≫
    (asIso (CochainComplex.spectralObjectMap (chainFiltrationMap
      (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M)) _ (H.monotone_cylinderPreimage hS)
      (H.pullbackSlice sq₁ 1 H.ι₁_h) (H.mapsTo_pullbackSlice _ _ _)))).symm

/-- The isomorphism of the pullbacks along `g₀` and `g₁`, followed by the map to the pullback along
`H`, is the map from the pullback along `g₀`. -/
@[reassoc (attr := simp)]
lemma pullbackSpectralObjectIsoOfHomotopy_hom_comp_slice :
    (pullbackSpectralObjectIsoOfHomotopy M H hS hp' sq₀ sq₁).hom ≫
        CochainComplex.spectralObjectMap (chainFiltrationMap
          (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M))
          (Set.monotone_preimage.comp hS) (H.monotone_cylinderPreimage hS)
          (H.pullbackSlice sq₁ 1 H.ι₁_h) (H.mapsTo_pullbackSlice _ _ _)) =
      CochainComplex.spectralObjectMap (chainFiltrationMap
        (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M)) (Set.monotone_preimage.comp hS)
        (H.monotone_cylinderPreimage hS) (H.pullbackSlice sq₀ 0 H.ι₀_h)
        (H.mapsTo_pullbackSlice _ _ _)) := by
  simp [pullbackSpectralObjectIsoOfHomotopy]

/-- The inverse comparison, followed by the map to the pullback along
`H`, is the map from the pullback along `g₁`. -/
@[reassoc (attr := simp)]
lemma pullbackSpectralObjectIsoOfHomotopy_inv_comp_slice :
    (pullbackSpectralObjectIsoOfHomotopy M H hS hp' sq₀ sq₁).inv ≫
        CochainComplex.spectralObjectMap (chainFiltrationMap
          (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M))
          (Set.monotone_preimage.comp hS) (H.monotone_cylinderPreimage hS)
          (H.pullbackSlice sq₀ 0 H.ι₀_h) (H.mapsTo_pullbackSlice _ _ _)) =
      CochainComplex.spectralObjectMap (chainFiltrationMap
        (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M)) (Set.monotone_preimage.comp hS)
        (H.monotone_cylinderPreimage hS) (H.pullbackSlice sq₁ 1 H.ι₁_h)
        (H.mapsTo_pullbackSlice _ _ _)) := by
  simp [pullbackSpectralObjectIsoOfHomotopy]

/-- **The comparison of the pullbacks along homotopic maps over the original fibration.** Let `B'`
be filtered by subsets `S' q`, let `f₀ : E₀ ⟶ E'` and `f₁ : E₁ ⟶ E'` preserve the filtrations by
preimages, and let the homotopy `H` carry each `S q` into `S' (q + s)`. Then on every page
`r ≥ s + 2` the isomorphism between the spectral sequences of `E₀` and `E₁` given by `H` commutes
with the morphisms induced by `f₀` and `f₁`. In the classical homological numbering, in which page
`r` is `E^{r - 1}`, this holds from `E^{s + 1}` on. -/
@[reassoc]
theorem spectralSequenceMap_pullbackSpectralObjectIsoOfHomotopy_hom_comp
    {S' : ℤ → Set B'} (hS' : Monotone S')
    (hf₀ : ∀ q, MapsTo f₀ (p₀ ⁻¹' S q) (p' ⁻¹' S' q))
    (hf₁ : ∀ q, MapsTo f₁ (p₁ ⁻¹' S q) (p' ⁻¹' S' q)) (s : ℤ)
    (hH : ∀ q τ x, x ∈ S q → H (τ, x) ∈ S' (q + s)) (r : ℤ) (hr : 2 ≤ r) (hsr : s + 2 ≤ r) :
    (spectralSequenceMap coreE₂Cohomological
          (pullbackSpectralObjectIsoOfHomotopy M H hS hp' sq₀ sq₁).hom).hom r hr ≫
        (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
          (Set.monotone_preimage.comp hS') f₁ hf₁).hom r hr =
      (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
        (Set.monotone_preimage.comp hS') f₀ hf₀).hom r hr := by
  have hφ := congrArg (fun α ↦ (spectralSequenceMap coreE₂Cohomological α).hom r hr)
    (pullbackSpectralObjectIsoOfHomotopy_hom_comp_slice M H hS hp' sq₀ sq₁)
  rw [Abelian.SpectralObject.spectralSequenceMap_comp, SpectralSequence.comp_hom,
    ← filteredSpaceSpectralSequenceMap_def, ← filteredSpaceSpectralSequenceMap_def] at hφ
  refine comp_filteredSpaceSpectralSequenceMap_hom_eq M _ _ (H.monotone_cylinderPreimage hS) _
    (H.mapsTo_pullbackSlice sq₀ 0 H.ι₀_h)
    (H.mapsTo_pullbackSlice sq₁ 1 H.ι₁_h) hf₀ hf₁
    (fun q ↦ quasiIso_chainFiltrationMap_app_of_isWeakHomotopyEquivalence M _ _ _
      (H.isWeakHomotopyEquivalence_pullbackSlice hp' sq₁ 1 _)
      (isWeakHomotopyEquivalence_restrict_pullbackSlice H hp' sq₁ 1 _) q)
    (c := _root_.TopCat.pullbackSnd H.h p')
    (H.pullbackSlice_comp_pullbackSnd sq₀ 0 _) (H.pullbackSlice_comp_pullbackSnd sq₁ 1 _) s
    (fun q z hz ↦ ?_) r hr hsr _ hφ
  -- The projection of the pullback along `H` to `E'` raises the filtrations by `s`.
  exact TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst H.h p').w
    (fun x hx ↦ hH q (_root_.TopCat.I.homeomorph x.2) x.1 hx) hz

/-- **The comparison of the pullbacks along homotopic maps on the abutments.** Under the
identifications of the abutments in degree `-n` with the singular homology of `E₀` and `E₁`, the
isomorphism of spectral objects given by a homotopy commutes with the maps to the homology of `E'`
induced by `f₀` and `f₁`. No condition on filtrations is needed. -/
@[reassoc]
theorem chainFiltrationAbutmentIso_hom_naturality_of_homotopy (n : ℕ) :
    ((pullbackSpectralObjectIsoOfHomotopy M H hS hp' sq₀ sq₁).hom.hom (-n)).app
          (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (chainFiltrationAbutmentIso _ (Set.monotone_preimage.comp hS) n).hom ≫
          HomologicalComplex.homologyMap
            (((singularChainComplexFunctor (ModuleCat.{u} A)).obj M).map f₁) n =
      (chainFiltrationAbutmentIso _ (Set.monotone_preimage.comp hS) n).hom ≫
        HomologicalComplex.homologyMap
          (((singularChainComplexFunctor (ModuleCat.{u} A)).obj M).map f₀) n := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} A)).obj M
  let c := _root_.TopCat.pullbackSnd H.h p'
  have e₀ := chainFiltrationAbutmentIso_hom_naturality (𝟙 F) (Set.monotone_preimage.comp hS)
    (H.monotone_cylinderPreimage hS) _
    (H.mapsTo_pullbackSlice sq₀ 0 H.ι₀_h) n
  have e₁ := chainFiltrationAbutmentIso_hom_naturality (𝟙 F) (Set.monotone_preimage.comp hS)
    (H.monotone_cylinderPreimage hS) _
    (H.mapsTo_pullbackSlice sq₁ 1 H.ι₁_h) n
  rw [NatTrans.id_app, Category.comp_id] at e₀ e₁
  -- Factor `f₀` and `f₁` through the pullback along `H`.
  have factor {Y : _root_.TopCat.{u}} (j : Y ⟶ _) (f : Y ⟶ E') (hj : j ≫ c = f) :
      HomologicalComplex.homologyMap (F.map f) n =
        HomologicalComplex.homologyMap (F.map j) n ≫
          HomologicalComplex.homologyMap (F.map c) n := by
    rw [← hj, F.map_comp, HomologicalComplex.homologyMap_comp]
  have hf₀ := factor _ f₀ (H.pullbackSlice_comp_pullbackSnd sq₀ 0 H.ι₀_h)
  have hf₁ := factor _ f₁ (H.pullbackSlice_comp_pullbackSnd sq₁ 1 H.ι₁_h)
  rw [hf₀, hf₁]
  rw [← reassoc_of% e₀, ← reassoc_of% e₁,
    ← pullbackSpectralObjectIsoOfHomotopy_hom_comp_slice M H hS hp' sq₀ sq₁]
  rw [Abelian.SpectralObject.comp_hom, NatTrans.comp_app, Category.assoc]

end Homotopy

section BaseChange

variable {A : Type w} [Ring A] (M : ModuleCat.{u} A) {E E' B B' : _root_.TopCat.{u}} {f : E ⟶ E'}
  {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'} {S : ℤ → Set B} {S' : ℤ → Set B'} (hS : Monotone S)
  (hS' : Monotone S')

/-- Let `E` be the pullback of a Serre fibration `p'` along a map `g` with a filtered right homotopy
inverse `k`. The map to `E` from its pullback along `k`, followed by `f : E ⟶ E'`, is the map to
`E'` from the pullback along `k ≫ g`, which is homotopic to the identity, so it induces isomorphisms
of pages. -/
private lemma isIso_filteredSpaceSpectralSequenceMap_hom_comp (hp' : serreFibrations p')
    (sq : IsPullback f p p' g) (hg : ∀ q, MapsTo g (S q) (S' q)) {k : B' ⟶ B}
    (hk : ∀ q, MapsTo k (S' q) (S q)) (H : _root_.TopCat.Homotopy (k ≫ g) (𝟙 B')) (s : ℤ)
    (hH : ∀ q τ x, x ∈ S' q → H (τ, x) ∈ S' (q + s)) (r : ℤ) (hr : 2 ≤ r) (hsr : s + 2 ≤ r) :
    IsIso ((filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS')
        (Set.monotone_preimage.comp hS) (_root_.TopCat.pullbackSnd k p) fun q ↦
          TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _
            (_root_.TopCat.isPullback_pullbackSnd_pullbackFst k p).w (hk q)).hom r hr ≫
      (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
        (Set.monotone_preimage.comp hS') f fun q ↦
          f.mapsTo_preimage_of_comp_eq_comp sq.w (hg q)).hom r hr) := by
  have sq' := _root_.TopCat.isPullback_pullbackSnd_pullbackFst k p
  have hk' (q : ℤ) := TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _ sq'.w (hk q)
  have hf (q : ℤ) := f.mapsTo_preimage_of_comp_eq_comp sq.w (hg q)
  have h := spectralSequenceMap_pullbackSpectralObjectIsoOfHomotopy_hom_comp M H hS' hp'
    (sq'.paste_horiz sq)
    IsPullback.of_id_fst hS' (fun q ↦ (hf q).comp (hk' q))
    (fun _ _ hx ↦ hx) s hH r hr hsr
  have hid := filteredSpaceSpectralSequenceMap_id M ((Set.monotone_preimage (f := p')).comp hS')
    fun _ _ hx ↦ hx
  rw [hid, SpectralSequence.id_hom, Category.comp_id,
    filteredSpaceSpectralSequenceMap_comp M _ (Set.monotone_preimage.comp hS) _ _ hk' _ hf,
    SpectralSequence.comp_hom] at h
  rw [← h]
  infer_instance

/-- **Base change of a Serre fibration along a filtered homotopy equivalence.** Let `E` be the
pullback of a Serre fibration `p' : E' ⟶ B'` along `g : B ⟶ B'`, and let `B` and `B'` be filtered by
increasing families of subsets which `g` preserves. Suppose that `g` has a homotopy inverse `k`
which preserves the filtrations, such that the homotopies from `k ≫ g` and from `g ≫ k` to the
identities raise the filtrations by at most `s`. Then the map `f : E ⟶ E'` induces an isomorphism
from the spectral sequence of `E`, filtered by the preimages of the `S q`, to that of `E'` on every
page `r ≥ s + 2`. In the classical homological numbering, in which page `r` is `E^{r - 1}`, this is
an isomorphism from `E^{s + 1}` on. -/
theorem isIso_filteredSpaceSpectralSequenceMap_hom_of_isPullback (hp' : serreFibrations p')
    (sq : IsPullback f p p' g) (hg : ∀ q, MapsTo g (S q) (S' q)) {k : B' ⟶ B}
    (hk : ∀ q, MapsTo k (S' q) (S q)) (H : _root_.TopCat.Homotopy (k ≫ g) (𝟙 B'))
    (K : _root_.TopCat.Homotopy (g ≫ k) (𝟙 B)) (s : ℤ)
    (hH : ∀ q τ x, x ∈ S' q → H (τ, x) ∈ S' (q + s))
    (hK : ∀ q τ x, x ∈ S q → K (τ, x) ∈ S (q + s)) (r : ℤ) (hr : 2 ≤ r) (hsr : s + 2 ≤ r) :
    IsIso ((filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
      (Set.monotone_preimage.comp hS') f fun q ↦
        f.mapsTo_preimage_of_comp_eq_comp sq.w (hg q)).hom r hr) := by
  have sq' := _root_.TopCat.isPullback_pullbackSnd_pullbackFst k p
  -- The map `u` to `E` from its pullback along `k`, followed by `f`, and preceded by the map from a
  -- second pullback along `g`: both composites induce isomorphisms, since `k ≫ g` and `g ≫ k` are
  -- homotopic to the identities.
  have h₁ := isIso_filteredSpaceSpectralSequenceMap_hom_comp M hS hS' hp' sq hg hk H s hH r hr hsr
  have h₂ := isIso_filteredSpaceSpectralSequenceMap_hom_comp M hS' hS
    (serreFibrations.of_isPullback sq hp') sq' hk hg K s hK r hr hsr
  let u := (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS')
    (Set.monotone_preimage.comp hS) (_root_.TopCat.pullbackSnd k p) fun q ↦
      TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _ sq'.w (hk q)).hom r hr
  let v := (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
    (Set.monotone_preimage.comp hS') (_root_.TopCat.pullbackSnd g (_root_.TopCat.pullbackFst k p))
      fun q ↦ TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _
        (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g _).w (hg q)).hom r hr
  let w := (filteredSpaceSpectralSequenceMap M (Set.monotone_preimage.comp hS)
    (Set.monotone_preimage.comp hS') f fun q ↦
      f.mapsTo_preimage_of_comp_eq_comp sq.w (hg q)).hom r hr
  have : IsIso (u ≫ w) := h₁
  have : IsIso (v ≫ u) := h₂
  have : IsIso u := IsIso.of_isIso_comp_of_isIso_comp h₂ h₁
  exact IsIso.of_isIso_comp_left u w

end BaseChange

end TauCeti.TopCat
