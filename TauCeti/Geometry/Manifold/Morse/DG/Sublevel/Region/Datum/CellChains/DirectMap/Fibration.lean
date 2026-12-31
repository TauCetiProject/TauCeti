/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration.TotalSpace
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap.Fibration

/-!
# Direct maps are maps of total spaces, over every commutative ring

Let `W₀` and `W₁` be regions of closed manifolds with maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, with DG
Morse data `D₀` and `D₁` over a commutative ring `k` and cell chains `Γ₀` and `Γ₁`. A map `W₀ → W₁`
over `Y`, up to a continuous family of Moore paths, induces the direct map
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap` of DG Morse homology. This file computes
it for coefficients in the DG local system of a map `p : Z → Y`, the chains on the homotopy fibre
of `p`. No condition on `k` is needed, so this includes `k = ℤ`.

If `W₀` and `W₁` are sublevel regions and `p` is a Serre fibration, the DG Morse homology of `Dᵢ` is
the homology of the pullback `Wᵢ ×_Y Z` of `p` along the given map `φᵢ`, the total space of the
pulled-back fibration (`TauCeti.DGMorseRegionDatum.CellChains.pullbackHomologyIso`), and for a map
`g : W₀ → W₁` with `φ₁ ∘ g = φ₀` the square

```
HM_n(W₀; C_*(F)) ----direct map----> HM_n(W₁; C_*(F))
       |                                    |
       ≅                                    ≅
       v                                    v
 H_n(W₀ ×_Y Z) ------(g × 1)_*------> H_n(W₁ ×_Y Z)
```

commutes (`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_pullbackHomologyIso_hom`).
In general, for every map `p` and every map over `Y` up to Moore paths, the direct map corresponds
under the fibration comparisons to the map of homotopy pullbacks which appends the paths
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_fibrationHomologyMap`). In particular
it commutes with the maps to the homology of the total space `Z` itself
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_totalSpaceHomologyMap`).

## Outline of the proof

The direct map is induced by a direct cocycle, which covers up to homotopy the push-forward of the
evaluated chains of `D₀` to those of `D₁`. Every such homotopy lift between the region cocycles
induces the map of homotopy pullbacks under the fibration comparisons
(`homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
Only the lifting property of the direct cocycle is used, and no spaces of continuation
trajectories.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `IsDirectCocycle.homologyMap_continuationHom_fibrationHomologyMap`: every direct cocycle induces
  the map of homotopy pullbacks.
* `directHomologyMap_app_fibrationHomologyMap`: so does the direct map in homology.
* `directHomologyMap_app_totalSpaceHomologyMap`: direct maps are compatible with the maps to the
  homology of `Z`.
* `directHomologyMap_app_pullbackHomologyIso_hom`: the direct map of a map `g` over `Y` is the map
  `g × 1` of the total spaces of the pulled-back fibrations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 (Theorem 7.2.1)
  and 9.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains}
  {Z : Type} [TopologicalSpace Z]

/-! ### Direct maps and maps of homotopy pullbacks -/

/-- **Direct cocycles induce the maps of homotopy pullbacks.** Let `ν` be a direct cocycle for a map
`f` over `Y` between the evaluation maps of `D₀` and `D₁`. Under the fibration comparisons, the map
which `ν` induces on DG Morse homology in degree `-n`, with coefficients in the DG local system of a
map `p : Z → Y`, corresponds to the map `(w, (z, γ)) ↦ (f w, (z, γ ⋆ τ w))` on the `n`-th homology
of the homotopy pullbacks, where `τ w` are the paths of `f`. -/
theorem IsDirectCocycle.homologyMap_continuationHom_fibrationHomologyMap
    {f : MooreOverMap D₀.eval D₁.eval} {ν : ContinuationCocycle D₀.cocycle D₁.cocycle}
    (h : Γ₀.IsDirectCocycle Γ₁ f ν) (p : C(Z, Y)) (n : ℕ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem k p y₀).isDGRightModule) (-n) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (f.pullbackMap p))) n := by
  rw [isDirectCocycle_iff, evaluatedChain_def, evaluatedChain_def] at h
  rw [fibrationHomologyMap_def, fibrationHomologyMap_def]
  -- `D₀.cocycle` and `D₁.cocycle` are the region cocycles by `cocycle_def`, proved by `rfl`, and
  -- the complexes `Dᵢ.complexFunctor.obj _` are the DG Morse complexes of the regions by
  -- `complexFunctor_obj`, also proved by `rfl`. They occur in the types of `ν` and of the morphisms
  -- in the square, so they are not rewritten: the region-level square is supplied by `exact`.
  exact D₀.isAdapted.homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift
    D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated D₁.isSublevelSaturated D₀.isMorseSmale
    D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.eval_eq D₁.eval_eq Γ₀.cellChainSystem Γ₁.cellChainSystem p h n

variable (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (p : C(Z, Y)) (n : ℕ)

/-- **The direct map is the map of homotopy pullbacks**, over every commutative ring. Under the
fibration comparisons, the direct map of a map `j` over `Y` on DG Morse homology in degree `-n`,
with coefficients in the DG local system of a map `p : Z → Y`, corresponds to the map which `j`
induces on the `n`-th homology of the homotopy pullbacks of `p` and the evaluation maps. -/
@[reassoc]
theorem directHomologyMap_app_fibrationHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((evalOverMap D₀ D₁ j).pullbackMap p))) n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.directHomologyMap_app h₁]
  exact hν.homologyMap_continuationHom_fibrationHomologyMap p n

/-- **Direct maps are compatible with the maps to the homology of the total space** of a map
`p : Z → Y`. -/
@[reassoc (attr := simp)]
theorem directHomologyMap_app_totalSpaceHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.totalSpaceHomologyMap p n = Γ₀.totalSpaceHomologyMap p n := by
  rw [totalSpaceHomologyMap_def, totalSpaceHomologyMap_def,
    directHomologyMap_app_fibrationHomologyMap_assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    MooreOverMap.proj_comp_pullbackSnd_comp_pullbackMap]

/-! ### Serre fibrations: direct maps are maps of pulled-back total spaces -/

section Serre

variable {p : C(Z, Y)} (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (n : ℕ)

/-- **The direct map of a map over `Y` up to Moore paths, for a Serre fibration.** Under the
isomorphisms with the homology of the pulled-back total spaces, followed by their inclusions in the
homotopy pullbacks, the direct map of `j` is the map of homotopy pullbacks which `j` induces. The
evaluation maps of the data do not appear. -/
@[reassoc]
theorem directHomologyMap_app_pullbackHomologyIso_hom_comp_homologyMap_incl
    (h₀ : D₀.IsSublevelRegion) :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        (Γ₁.pullbackHomologyIso h₁ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom (MooreReplacementPullback.incl p φ₁))) n =
      (Γ₀.pullbackHomologyIso h₀ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((j.pullbackMap p).comp (MooreReplacementPullback.incl p φ₀)))) n := by
  -- Following the homotopy of `D₁` forwards and backwards can be left out.
  have h : ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).comp (evalOverMap D₀ D₁ j)).Homotopic
      (j.comp (.ofTrack D₀.evalHomotopy.symm)) := by
    simpa only [evalOverMap_def, MooreOverMap.comp_assoc, MooreOverMap.id_comp] using
      (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₁.evalHomotopy).comp_left
        (j.comp (.ofTrack D₀.evalHomotopy.symm))
  rw [pullbackHomologyIso_hom_comp_homologyMap_incl, homotopyPullbackHomologyMap_def,
    MooreReplacementPullback.homotopyEquivOfHomotopy_toFun,
    directHomologyMap_app_fibrationHomologyMap_assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    ← MooreOverMap.pullbackMap_comp, TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
      (f := TopCat.ofHom _) (g := TopCat.ofHom _) (h.pullbackMap p).some n,
    ← homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc, homotopyPullbackHomologyMap_def,
    MooreReplacementPullback.homotopyEquivOfHomotopy_toFun, Category.assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap, MooreOverMap.pullbackMap_comp]

/-- **Direct maps are maps of total spaces**, over every commutative ring. Let `g : W₀ → W₁` be a
map of sublevel regions, `φ₁ : W₁ → Y` a map, `D₀` and `D₁` DG Morse data for `φ₁ ∘ g` and `φ₁`, and
`p : Z → Y` a Serre fibration. Under the isomorphisms of the DG Morse homologies with coefficients
in the DG local system of `p` with the homologies of the total spaces `W₀ ×_Y Z` and `W₁ ×_Y Z` of
the pulled-back fibrations, the direct map of `g` is the map induced by `(w, z) ↦ (g w, z)`. -/
@[reassoc]
theorem directHomologyMap_app_pullbackHomologyIso_hom {g : C(W₀, W₁)}
    {D₀ : DGMorseRegionDatum E (φ₁.comp g) y₀ k} (Γ₀ : D₀.CellChains) (h₀ : D₀.IsSublevelRegion) :
    (Γ₀.directHomologyMap Γ₁ h₁ (.ofComp g φ₁) (-n)).app (fibrationLocalSystem k p y₀) ≫
        (Γ₁.pullbackHomologyIso h₁ hp n).hom =
      (Γ₀.pullbackHomologyIso h₀ hp n).hom ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (ContinuousMap.mapPullbackFst g (φ₁.coe_comp g).symm p))) n := by
  have := MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl k hp φ₁
  rw [← cancel_mono (homologyMap ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom (MooreReplacementPullback.incl p φ₁))) n), Category.assoc, Category.assoc,
    directHomologyMap_app_pullbackHomologyIso_hom_comp_homologyMap_incl h₁ _ hp n h₀,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    MooreOverMap.pullbackMap_ofComp_comp_incl]

end Serre

end TauCeti.DGMorseRegionDatum.CellChains
