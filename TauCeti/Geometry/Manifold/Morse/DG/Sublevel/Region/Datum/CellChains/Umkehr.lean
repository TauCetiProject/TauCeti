/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Cochain

/-!
# Pullbacks and Umkehr maps of regions over every commutative ring

Let `W₀` and `W₁` be regions of closed manifolds of dimensions `n₀` and `n₁`, with maps
`φ₀ : W₀ → Y` and `φ₁ : W₁ → Y` to a based space, and DG Morse data `D₀` and `D₁` over a commutative
ring `k`. A map `j : W₀ → W₁` over `Y` induces the direct maps
`j_* : H_*(W₀; φ₀^* 𝓕) → H_*(W₁; φ₁^* 𝓕)` of
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap`, when `W₁` is a
union of path components of a strict sublevel. This file constructs two maps in the opposite
direction, for every commutative ring `k` and for data with cell chains
(`TauCeti.DGMorseRegionDatum.CellChains`):

* the **pullback** `j^*` from the cohomology of the DG Morse cochains of `D₁` to that of `D₀`
  (`TauCeti.DGMorseRegionDatum.CellChains.pullbackCohomologyMap`);
* the **Umkehr map** `j_!` from the homology of the relative complex of `D₁`
  (`TauCeti.DGMorseRegionDatum.relativeComplexFunctor`) to that of `D₀`, which changes the
  homological degree by `n₀ - n₁` (`TauCeti.DGMorseRegionDatum.CellChains.umkehrHomologyMap`). It is
  the conjugate of the pullback by the duality
  `TauCeti.DGMorseRegionDatum.lefschetzDualityIso`.

Both are natural in the DG local system `𝓕`, depend only on the homotopy class of `j` over `Y`, and
are contravariantly functorial.

## The construction

A direct cocycle for `j` (`TauCeti.DGMorseRegionDatum.CellChains.IsDirectCocycle`) is a continuation
cocycle `ν` between the Barraud–Cornea cocycles of `D₀` and `D₁`, unique up to a parametrized
cocycle. Its transpose is a continuation cocycle between the cochain cocycles, in the opposite
direction, unique up to the transposed parametrized cocycles. So the map which it induces in
cohomology depends only on `j` and on the cell chains. No transversality of `j` and no orientation
of spaces of continuation trajectories is needed. When `1` is the only unit of `k`, the spaces of
continuation trajectories of every direct map datum along `j` induce the pullback, and so the Umkehr
map (`TauCeti.DGMorseRegionDatum.DirectMapDatum.whiskerRight_cochainCocycleHom`).

For closed manifolds there is also an Umkehr morphism of DG Morse complexes,
`TauCeti.DGMorseDatum.MapDatum.umkehrHom`, built from a chain system on the continuation spaces. It
needs such a chain system as an input, and it allows a change of the base space `Y`. The two
constructions are not compared here.

## Topological meaning

The relative complex is a regrading of the cochains by the dimension of the ambient manifold, and
the constructions and the functorial laws of this file are statements about these algebraic models.
They assume that `W₁` is a sublevel region (`TauCeti.DGMorseRegionDatum.IsSublevelRegion`), and ask
of `W₀` only that it has a datum with cell chains.

Suppose that both `W₀` and `W₁` are sublevel regions. Let `V₀ ⊆ W₀` and `V₁ ⊆ W₁` be the compact
sublevels, with boundary, described in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Cochain`. Since the data have cell chains,
the complexes are models of the topological invariants, and the two maps read

* `j^* : H^*(W₁; φ₁^* 𝓕) → H^*(W₀; φ₀^* 𝓕)`,
* `j_! : H_*(V₁, ∂V₁; φ₁^* 𝓕 ⊗ or_{V₁}) → H_{* + n₀ - n₁}(V₀, ∂V₀; φ₀^* 𝓕 ⊗ or_{V₀})`,

with the orientation local systems `or_{V₁}` and `or_{V₀}`. Orientations of `V₀` and `V₁` trivialise
them, but none are assumed. Up to these local systems, for the inclusion `j` of a sublevel region
`W₀` in a closed manifold `W₁` the Umkehr map is then the restriction `H_*(W₁) → H_*(V₀, ∂V₀)`, and
for the projection `j` of the unit disc bundle of a vector bundle of rank `r` over a closed manifold
it raises the degree by `r`, as the Thom isomorphism does. The map `j` is defined on `W₀` only, and
it need not send `∂V₀` to `∂V₁`. These comparisons with singular homology are not formalised here.
Without the hypothesis on `W₀` the description of the target of `j_!` fails: when `W₀` is a single
minimum, its relative complex has its generator in homological degree `n₀`.

## The kernel of the Umkehr map of a composite

For maps `u : W₀ → W₁` and `j : W₁ → W₂`, functoriality `(j ∘ u)_! = u_! ∘ j_!` shows that a class
in the kernel of `j_!` is in the kernel of `(j ∘ u)_!`
(`TauCeti.DGMorseRegionDatum.CellChains.ker_umkehrHomologyMap_app_le`). Barraud, Damian,
Humilière and Oancea apply this to the projection `j = π : U → Q` of a domain `U ⊂ T^*Q` and a map
`u : S → U` from a closed manifold of the dimension of `Q`, where a degree formula bounds the kernel
of `(π ∘ u)_!`.

## Main definitions

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `pullbackCohomologyMap`, `pullbackCohomologyIso`: the pullback in DG Morse cohomology, and its
  isomorphism for a homotopy equivalence over `Y`.
* `umkehrHomologyMap`, `umkehrHomologyIso`: the Umkehr map in the homology of the relative
  complexes, and its isomorphism for a homotopy equivalence over `Y`.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `IsDirectCocycle.pullbackCohomologyMap_eq`, `IsDirectCocycle.pullbackCohomologyMap_app`: every
  direct cocycle computes the pullback.
* `pullbackCohomologyMap_eq_of_homotopic`, `umkehrHomologyMap_eq_of_homotopic`: homotopy
  invariance.
* `pullbackCohomologyMap_id`, `pullbackCohomologyMap_comp`, `umkehrHomologyMap_id`,
  `umkehrHomologyMap_comp`: contravariant functoriality.
* `ker_umkehrHomologyMap_app_le`: the kernel of `j_!` is contained in that of `(j ∘ u)_!`.

In the namespace `TauCeti.DGMorseRegionDatum`:

* `DirectMapDatum.whiskerRight_cochainCocycleHom`: when `1` is the only unit, the continuation
  trajectories of a direct map datum compute the pullback.
* `nonempty_cochainComplexFunctor_comp_homologyFunctor_iso`,
  `nonempty_relativeComplexFunctor_comp_homologyFunctor_iso`: for a sublevel region and chain
  systems which extend to the Latour cells, the DG Morse cohomology and the homology of the relative
  complex do not depend on the datum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5 and Proposition 5.13.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M''] {W₂ : Set M''}
  {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {φ₂ : C(W₂, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  {D₂ : DGMorseRegionDatum E'' φ₂ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [DecidablePred (· ∈ W₂)]

namespace CellChains

variable {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains} {Γ₂ : D₂.CellChains}
  {ν : ContinuationCocycle D₀.cocycle D₁.cocycle} {j j' : MooreOverMap φ₀ φ₁}

/-! ### Pullbacks in cohomology -/

variable (Γ₀ Γ₁) in
/-- **The pullback in DG Morse cohomology** of a map `j` over `Y` from `φ₀` to `φ₁`, into a sublevel
region, over every commutative ring and for given cell chains: the map in cohomology induced by the
transpose of any direct cocycle for `j`. It is natural in the DG local system. -/
def pullbackCohomologyMap (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (l : ℤ) :
    D₁.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l ⟶
      D₀.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l :=
  Functor.whiskerRight
    (cochainCocycleHom (Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁).choose) _

/-- **Every direct cocycle computes the pullback in cohomology**: the pullback is the map in
cohomology of the morphism of DG Morse cochains induced by any direct cocycle. -/
theorem IsDirectCocycle.pullbackCohomologyMap_eq
    (h : Γ₀.IsDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) ν) (h₁ : D₁.IsSublevelRegion) (l : ℤ) :
    Γ₀.pullbackCohomologyMap.{uM} Γ₁ h₁ j l = Functor.whiskerRight (cochainCocycleHom ν) _ := by
  obtain ⟨η⟩ := (Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j)
    h₁).choose_spec.nonempty_parametrizedCocycle h h₁
  ext 𝓕 : 2
  rw [pullbackCohomologyMap, Functor.whiskerRight_app, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyFunctor_map]
  exact homologyMap_cochainCocycleHom_app_eq η 𝓕 l

/-- At a DG local system, the pullback is the map in cohomology of the morphism of DG Morse cochains
induced by any direct cocycle. -/
theorem IsDirectCocycle.pullbackCohomologyMap_app
    (h : Γ₀.IsDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) ν) (h₁ : D₁.IsSublevelRegion) (l : ℤ)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (Γ₀.pullbackCohomologyMap Γ₁ h₁ j l).app 𝓕 =
      HomologicalComplex.homologyMap ((cochainCocycleHom ν).app 𝓕) l := by
  rw [h.pullbackCohomologyMap_eq h₁, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map]

/-- **Homotopy invariance**: homotopic maps over `Y` have the same pullback in cohomology. -/
theorem pullbackCohomologyMap_eq_of_homotopic (h₁ : D₁.IsSublevelRegion) (hj : j.Homotopic j')
    (l : ℤ) :
    Γ₀.pullbackCohomologyMap.{uM} Γ₁ h₁ j l = Γ₀.pullbackCohomologyMap Γ₁ h₁ j' l := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.pullbackCohomologyMap_eq h₁,
    (hν.of_homotopic (hj.evalOverMap D₀ D₁)).pullbackCohomologyMap_eq h₁]

/-- The pullback along the identity is the identity. -/
@[simp]
theorem pullbackCohomologyMap_id (Γ₀ : D₀.CellChains) (h₀ : D₀.IsSublevelRegion) (l : ℤ) :
    Γ₀.pullbackCohomologyMap.{uM} Γ₀ h₀ (.id φ₀) l = 𝟙 _ := by
  classical
  rw [((isDirectCocycle_refl Γ₀).of_homotopic
    (evalOverMap_id_homotopic D₀).symm).pullbackCohomologyMap_eq h₀, cochainCocycleHom_refl,
    Functor.whiskerRight_id']

/-- **Functoriality**: the pullback along a composite over `Y` is the composite of the pullbacks, in
the opposite order. -/
@[reassoc]
theorem pullbackCohomologyMap_comp (h₁ : D₁.IsSublevelRegion) (h₂ : D₂.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (j' : MooreOverMap φ₁ φ₂) (l : ℤ) :
    Γ₁.pullbackCohomologyMap.{uM} Γ₂ h₂ j' l ≫ Γ₀.pullbackCohomologyMap Γ₁ h₁ j l =
      Γ₀.pullbackCohomologyMap Γ₂ h₂ (j'.comp j) l := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  obtain ⟨μ, hμ⟩ := Γ₁.exists_isDirectCocycle Γ₂ (evalOverMap D₁ D₂ j') h₂
  rw [hν.pullbackCohomologyMap_eq h₁, hμ.pullbackCohomologyMap_eq h₂,
    ((hν.comp hμ).of_homotopic
      (evalOverMap_comp_homotopic D₀ D₁ D₂ j j')).pullbackCohomologyMap_eq h₂,
    cochainCocycleHom_comp, Functor.whiskerRight_comp]

variable (Γ₀ Γ₁) in
/-- **Homotopy equivalences over `Y` between sublevel regions induce isomorphisms in DG Morse
cohomology**, natural in the DG local system. -/
def pullbackCohomologyIso (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (l : ℤ) :
    D₁.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l ≅
      D₀.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l where
  hom := Γ₀.pullbackCohomologyMap Γ₁ h₁ j l
  inv := Γ₁.pullbackCohomologyMap Γ₀ h₀ i l
  hom_inv_id := by
    rw [pullbackCohomologyMap_comp, pullbackCohomologyMap_eq_of_homotopic h₁ hji,
      pullbackCohomologyMap_id]
  inv_hom_id := by
    rw [pullbackCohomologyMap_comp, pullbackCohomologyMap_eq_of_homotopic h₀ hij,
      pullbackCohomologyMap_id]

@[simp]
theorem pullbackCohomologyIso_hom (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (l : ℤ) :
    (Γ₀.pullbackCohomologyIso.{uM} Γ₁ h₀ h₁ j i hij hji l).hom =
      Γ₀.pullbackCohomologyMap Γ₁ h₁ j l :=
  (rfl)

@[simp]
theorem pullbackCohomologyIso_inv (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (i : MooreOverMap φ₁ φ₀) (hij : (i.comp j).Homotopic (.id φ₀))
    (hji : (j.comp i).Homotopic (.id φ₁)) (l : ℤ) :
    (Γ₀.pullbackCohomologyIso.{uM} Γ₁ h₀ h₁ j i hij hji l).inv =
      Γ₁.pullbackCohomologyMap Γ₀ h₀ i l :=
  (rfl)

/-! ### Umkehr maps in the homology of the relative complexes -/

variable (Γ₀ Γ₁) in
/-- **The Umkehr map** `j_!` of a map `j` over `Y` from `φ₀ : W₀ → Y` to `φ₁ : W₁ → Y`, into a
sublevel region, for regions of manifolds of dimensions `n₀` and `n₁`, over every commutative ring
and for given cell chains: the map from the homology of the relative complex of `D₁` to that of `D₀`
which is the pullback in cohomology, read through the duality `lefschetzDualityIso`. It goes from
cohomological degree `i` to degree `i'`, where `n₁ + i = n₀ + i'`, and is natural in the DG local
system. When `W₀` is a sublevel region too, it is a model of the topological Umkehr map between the
homologies of compact sublevels relative to their boundaries; see the module docstring. -/
def umkehrHomologyMap (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (i i' : ℤ)
    (hi : (Module.finrank ℝ E' : ℤ) + i = Module.finrank ℝ E + i') :
    D₁.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i ⟶
      D₀.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i' :=
  (D₁.lefschetzDualityIso i _ hi).hom ≫ Γ₀.pullbackCohomologyMap Γ₁ h₁ j _ ≫
    (D₀.lefschetzDualityIso i' _ rfl).inv

/-- The Umkehr map is the conjugate of the pullback in cohomology by `lefschetzDualityIso`, in any
degree `l` equal to `n₁ + i` and `n₀ + i'`. -/
theorem umkehrHomologyMap_def (h₁ : D₁.IsSublevelRegion) (i i' l : ℤ)
    (hl : (Module.finrank ℝ E' : ℤ) + i = l) (hl' : (Module.finrank ℝ E : ℤ) + i' = l) :
    Γ₀.umkehrHomologyMap.{uM} Γ₁ h₁ j i i' (hl.trans hl'.symm) =
      (D₁.lefschetzDualityIso i l hl).hom ≫ Γ₀.pullbackCohomologyMap Γ₁ h₁ j l ≫
        (D₀.lefschetzDualityIso i' l hl').inv := by
  subst hl'
  rfl

/-- **The Umkehr map corresponds to the pullback** under `lefschetzDualityIso`. -/
@[reassoc]
theorem umkehrHomologyMap_comp_lefschetzDualityIso_hom (h₁ : D₁.IsSublevelRegion) (i i' l : ℤ)
    (hl : (Module.finrank ℝ E' : ℤ) + i = l) (hl' : (Module.finrank ℝ E : ℤ) + i' = l) :
    Γ₀.umkehrHomologyMap.{uM} Γ₁ h₁ j i i' (hl.trans hl'.symm) ≫
        (D₀.lefschetzDualityIso i' l hl').hom =
      (D₁.lefschetzDualityIso i l hl).hom ≫ Γ₀.pullbackCohomologyMap Γ₁ h₁ j l := by
  rw [umkehrHomologyMap_def h₁ i i' l hl hl', Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- **Homotopy invariance**: homotopic maps over `Y` have the same Umkehr map. -/
theorem umkehrHomologyMap_eq_of_homotopic (h₁ : D₁.IsSublevelRegion) (hj : j.Homotopic j')
    (i i' : ℤ) (hi : (Module.finrank ℝ E' : ℤ) + i = Module.finrank ℝ E + i') :
    Γ₀.umkehrHomologyMap.{uM} Γ₁ h₁ j i i' hi = Γ₀.umkehrHomologyMap Γ₁ h₁ j' i i' hi := by
  rw [umkehrHomologyMap, umkehrHomologyMap, pullbackCohomologyMap_eq_of_homotopic h₁ hj]

/-- The Umkehr map of the identity is the identity. -/
@[simp]
theorem umkehrHomologyMap_id (Γ₀ : D₀.CellChains) (h₀ : D₀.IsSublevelRegion) (i : ℤ) :
    Γ₀.umkehrHomologyMap.{uM} Γ₀ h₀ (.id φ₀) i i rfl = 𝟙 _ := by
  rw [umkehrHomologyMap, pullbackCohomologyMap_id, Category.id_comp, Iso.hom_inv_id]

/-- **Functoriality**: `(j' ∘ j)_! = j_! ∘ j'_!` for maps `j : W₀ → W₁` and `j' : W₁ → W₂` over `Y`
into sublevel regions. -/
@[reassoc]
theorem umkehrHomologyMap_comp (h₁ : D₁.IsSublevelRegion) (h₂ : D₂.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (j' : MooreOverMap φ₁ φ₂) (i i' i'' : ℤ)
    (hi : (Module.finrank ℝ E'' : ℤ) + i = Module.finrank ℝ E' + i')
    (hi' : (Module.finrank ℝ E' : ℤ) + i' = Module.finrank ℝ E + i'') :
    Γ₁.umkehrHomologyMap.{uM} Γ₂ h₂ j' i i' hi ≫ Γ₀.umkehrHomologyMap Γ₁ h₁ j i' i'' hi' =
      Γ₀.umkehrHomologyMap Γ₂ h₂ (j'.comp j) i i'' (hi.trans hi') := by
  rw [umkehrHomologyMap_def h₂ i i' _ (hi.trans hi') hi', umkehrHomologyMap, umkehrHomologyMap,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, pullbackCohomologyMap_comp_assoc]

/-- **The kernel of the Umkehr map of a composite contains that of the second map**: for maps
`u : W₀ → W₁` and `j : W₁ → W₂` over `Y` into sublevel regions, a class in the homology of the
relative complex of `D₂` killed by `j_!` is killed by `(j ∘ u)_!`
(Barraud–Damian–Humilière–Oancea, *Floer homology with DG coefficients*, proof of
Proposition 5.13). -/
theorem ker_umkehrHomologyMap_app_le (h₁ : D₁.IsSublevelRegion) (h₂ : D₂.IsSublevelRegion)
    (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) (Γ₂ : D₂.CellChains)
    (u : MooreOverMap φ₀ φ₁) (j : MooreOverMap φ₁ φ₂) (i i' i'' : ℤ)
    (hi : (Module.finrank ℝ E'' : ℤ) + i = Module.finrank ℝ E' + i')
    (hi' : (Module.finrank ℝ E' : ℤ) + i' = Module.finrank ℝ E + i'')
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    LinearMap.ker ((Γ₁.umkehrHomologyMap Γ₂ h₂ j i i' hi).app 𝓕).hom ≤
      LinearMap.ker ((Γ₀.umkehrHomologyMap Γ₂ h₂ (j.comp u) i i'' (hi.trans hi')).app 𝓕).hom := by
  rw [← umkehrHomologyMap_comp (Γ₁ := Γ₁) h₁ h₂ u j i i' i'' hi hi', NatTrans.comp_app,
    ModuleCat.hom_comp]
  exact LinearMap.ker_le_ker_comp _ _

variable (Γ₀ Γ₁) in
/-- **Homotopy equivalences over `Y` between sublevel regions induce isomorphisms in the homology of
the relative complexes**, natural in the DG local system. The dimensions of the ambient manifolds
may differ, and the degree changes by their difference. -/
def umkehrHomologyIso (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (e : MooreOverMap φ₁ φ₀) (hej : (e.comp j).Homotopic (.id φ₀))
    (hje : (j.comp e).Homotopic (.id φ₁)) (i i' : ℤ)
    (hi : (Module.finrank ℝ E' : ℤ) + i = Module.finrank ℝ E + i') :
    D₁.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i ≅
      D₀.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i' where
  hom := Γ₀.umkehrHomologyMap Γ₁ h₁ j i i' hi
  inv := Γ₁.umkehrHomologyMap Γ₀ h₀ e i' i hi.symm
  hom_inv_id := by
    rw [umkehrHomologyMap_comp, umkehrHomologyMap_eq_of_homotopic h₁ hje, umkehrHomologyMap_id]
  inv_hom_id := by
    rw [umkehrHomologyMap_comp, umkehrHomologyMap_eq_of_homotopic h₀ hej, umkehrHomologyMap_id]

@[simp]
theorem umkehrHomologyIso_hom (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (e : MooreOverMap φ₁ φ₀) (hej : (e.comp j).Homotopic (.id φ₀))
    (hje : (j.comp e).Homotopic (.id φ₁)) (i i' : ℤ)
    (hi : (Module.finrank ℝ E' : ℤ) + i = Module.finrank ℝ E + i') :
    (Γ₀.umkehrHomologyIso.{uM} Γ₁ h₀ h₁ j e hej hje i i' hi).hom =
      Γ₀.umkehrHomologyMap Γ₁ h₁ j i i' hi :=
  (rfl)

@[simp]
theorem umkehrHomologyIso_inv (h₀ : D₀.IsSublevelRegion) (h₁ : D₁.IsSublevelRegion)
    (j : MooreOverMap φ₀ φ₁) (e : MooreOverMap φ₁ φ₀) (hej : (e.comp j).Homotopic (.id φ₀))
    (hje : (j.comp e).Homotopic (.id φ₁)) (i i' : ℤ)
    (hi : (Module.finrank ℝ E' : ℤ) + i = Module.finrank ℝ E + i') :
    (Γ₀.umkehrHomologyIso.{uM} Γ₁ h₀ h₁ j e hej hje i i' hi).inv =
      Γ₁.umkehrHomologyMap Γ₀ h₀ e i' i hi.symm :=
  (rfl)

end CellChains

/-! ### Continuation trajectories compute the pullback -/

/-- **The continuation trajectories of a direct map datum compute the pullback in cohomology.** When
`1` is the only unit of the coefficients, let `T` be a direct map datum along `g : W₀ → W₁` and a
homotopy `Hj` from `φ₀` to `φ₁ ∘ g`, into a sublevel region. The morphism of DG Morse cochains of
its cocycle, given by the spaces of continuation trajectories, induces in cohomology the pullback
along `g` and the tracks of `Hj`, for all cell chains. -/
theorem DirectMapDatum.whiskerRight_cochainCocycleHom [Subsingleton kˣ] {g : C(M, M')}
    {hg : MapsTo g W₀ W₁} {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))}
    (T : D₀.DirectMapDatum D₁ Hj) (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains)
    (h₁ : D₁.IsSublevelRegion) (l : ℤ) :
    Functor.whiskerRight (cochainCocycleHom.{uM} T.cocycle)
        (HomologicalComplex.homologyFunctor _ _ l) =
      Γ₀.pullbackCohomologyMap Γ₁ h₁ (.ofHomotopy _ Hj) l :=
  (((T.isDirectCocycle Γ₀ Γ₁).of_homotopic
    T.ofHomotopy_evalHomotopy_homotopic).pullbackCohomologyMap_eq h₁ l).symm

/-! ### Independence of the datum -/

section Independence

variable {D D' : DGMorseRegionDatum E φ₀ y₀ k}

/-- **The DG Morse cohomology of a region does not depend on the datum**, over every commutative
ring: two DG Morse data for the same map `φ₀ : W₀ → Y`, for whose Morse functions `W₀` is a union of
path components of a strict sublevel, and whose chain systems extend to the Latour cells, have
isomorphic DG Morse cohomologies, naturally in the DG local system. -/
theorem nonempty_cochainComplexFunctor_comp_homologyFunctor_iso
    (h : D.IsSublevelRegion) (h' : D'.IsSublevelRegion)
    (hD : D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem)
    (hD' : D'.isAdapted.ExtendsToLatourCells D'.level_ne D'.chainSystem) (l : ℤ) :
    Nonempty (D.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l ≅
      D'.cochainComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ l) := by
  obtain ⟨Γ⟩ := nonempty_cellChains_iff.2 hD
  obtain ⟨Γ'⟩ := nonempty_cellChains_iff.2 hD'
  exact ⟨Γ'.pullbackCohomologyIso Γ h' h (.id φ₀) (.id φ₀)
    (by rw [MooreOverMap.id_comp]) (by rw [MooreOverMap.id_comp]) l⟩

/-- **The homology of the relative complex of a region does not depend on the datum**, over every
commutative ring, under the hypotheses of
`TauCeti.DGMorseRegionDatum.nonempty_cochainComplexFunctor_comp_homologyFunctor_iso`. -/
theorem nonempty_relativeComplexFunctor_comp_homologyFunctor_iso
    (h : D.IsSublevelRegion) (h' : D'.IsSublevelRegion)
    (hD : D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem)
    (hD' : D'.isAdapted.ExtendsToLatourCells D'.level_ne D'.chainSystem) (i : ℤ) :
    Nonempty (D.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i ≅
      D'.relativeComplexFunctor.{uM} ⋙ HomologicalComplex.homologyFunctor _ _ i) := by
  obtain ⟨e⟩ := nonempty_cochainComplexFunctor_comp_homologyFunctor_iso.{uM} h h' hD hD'
    (Module.finrank ℝ E + i)
  exact ⟨D.lefschetzDualityIso i _ rfl ≪≫ e ≪≫ (D'.lefschetzDualityIso i _ rfl).symm⟩

end Independence

end TauCeti.DGMorseRegionDatum
