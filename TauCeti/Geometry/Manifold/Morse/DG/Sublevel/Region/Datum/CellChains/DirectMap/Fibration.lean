/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration.TotalSpace
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.HomotopyLift

/-!
# Direct maps are maps of total spaces, over every commutative ring

Let `W₀` and `W₁` be regions of closed manifolds with maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, and DG
Morse data `D₀` and `D₁` over a commutative ring `k`. A map `j` over `Y` up to Moore paths, that is,
a map `W₀ → W₁` with a family of paths `τ w` from `φ₀ w` to `φ₁ (j w)`, has a direct map between the
DG Morse homologies of `D₀` and `D₁`, for given cell chains, when `W₁` is a union of path components
of a strict sublevel, for instance a whole closed manifold
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap`). It is defined by an algebraic
lifting property, which does not say what it computes.

This file computes it for the coefficients in the DG local system `C_*(F')` of a map `p : Z → Y`.
The fibration comparisons take the DG Morse homology of `D₀` and `D₁` to the homology of the
homotopy pullbacks of `p`, and under them the direct map of `j` is the map which `j` induces on
total spaces, `(w, (z, γ)) ↦ (j w, (z, γ ⋆ τ w))`:

```text
HM(D₀; C_*(F'))  ⟶  HM(D₁; C_*(F'))
       ↓                   ↓
 H(W₀ ×_Y Z')    ⟶    H(W₁ ×_Y Z')
```

There are two forms. In
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_fibrationHomologyMap` the homotopy
pullbacks are those along the evaluation maps `θ₀` and `θ₁` of the data, where the comparisons take
their values. In
`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_homotopyPullbackHomologyMap` they are
those along the given maps `φ₀` and `φ₁`, to which `θ₀` and `θ₁` are homotopic
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), and the lower map is the one
of `j` itself. This form does not mention the choices made in the data, so it can be used to compute
direct limits.

As the comparison of a sublevel region is an isomorphism, this determines the direct map. It is an
isomorphism if and only if `j` induces an isomorphism on the homology of the homotopy pullbacks, and
in particular if the map of homotopy pullbacks is a homotopy equivalence. Followed by the projection
`(w, (z, γ)) ↦ z`, the comparisons give maps from the DG Morse homology to the homology of `Z`, and
these are compatible with all direct maps
(`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_totalSpaceHomologyMap`).

If `W₀` and `W₁` are sublevel regions and `p` is a Serre fibration, the DG Morse homology of `Dᵢ` is
the homology of the pullback `Wᵢ ×_Y Z` of `p` along the given map `φᵢ`, the total space of the
pulled-back fibration (`TauCeti.DGMorseRegionDatum.CellChains.pullbackHomologyIso`), and for a map
`g : W₀ → W₁` with `φ₁ ∘ g = φ₀` the square

```text
HM_n(W₀; C_*(F)) ----direct map----> HM_n(W₁; C_*(F))
       |                                    |
       ≅                                    ≅
       v                                    v
 H_n(W₀ ×_Y Z) ------(g × 1)_*------> H_n(W₁ ×_Y Z)
```

commutes (`TauCeti.DGMorseRegionDatum.CellChains.directHomologyMap_app_pullbackHomologyIso_hom`).

These statements hold for all coefficient rings and all cell chains. Over `ℤ` the vertical maps
depend on the cell chains, as the direct map does: both change by the signs of the orientations of
the unstable manifolds. For a ring whose only unit is `1`, the direct map can be defined by spaces
of continuation trajectories along a Morse–Smale map (`TauCeti.DGMorseRegionDatum.DirectMapDatum`).
Its cocycle is a direct cocycle, so both forms hold for it as well, on regions which need not be
sublevel regions
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_fibrationHomologyMap`,
`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_homotopyPullbackHomologyMap`).

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `IsDirectCocycle.homologyMap_cocycleHom_app_fibrationHomologyMap` and
  `IsDirectCocycle.homologyMap_cocycleHom_app_homotopyPullbackHomologyMap`: the squares for the
  homotopy pullbacks along the evaluation maps and along the given maps, for a direct cocycle.
* `directHomologyMap_app_fibrationHomologyMap` and
  `directHomologyMap_app_homotopyPullbackHomologyMap`: the two squares, for the direct map in
  homology.
* `directHomologyMap_app_totalSpaceHomologyMap`: compatibility with the maps to the homology of `Z`.
* `isIso_directHomologyMap_app_iff`: when the direct map is an isomorphism.
* `directHomologyMap_app_pullbackHomologyIso_hom`: for a Serre fibration `p`, the direct map of a
  map `g` over `Y` is the map `g × 1` of the total spaces of the pulled-back fibrations.

In the namespace `TauCeti.DGMorseRegionDatum.DirectMapDatum`:

* `homologyMap_hom_app_fibrationHomologyMap` and
  `homologyMap_hom_app_homotopyPullbackHomologyMap`: the two squares, for the direct map of a direct
  map datum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Proposition 13.2.5).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}

variable [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {Z : Type} [TopologicalSpace Z]

namespace CellChains

variable {Γ₀ : D₀.CellChains} {Γ₁ : D₁.CellChains}

/-- **Direct cocycles and maps of homotopy pullbacks.** Let `ν` be a direct cocycle for a map `f`
over `Y` between the evaluation maps of `D₀` and `D₁`. Under the fibration comparisons, the map
which `ν` induces on DG Morse homology in degree `-n`, with coefficients in the DG local system of a
map `p : Z → Y`, corresponds to the map which `f` induces on the `n`-th homology of the homotopy
pullbacks. The region `W₁` need not be a sublevel region. -/
theorem IsDirectCocycle.homologyMap_cocycleHom_app_fibrationHomologyMap
    {f : MooreOverMap D₀.eval D₁.eval} {ν : ContinuationCocycle D₀.cocycle D₁.cocycle}
    (h : Γ₀.IsDirectCocycle Γ₁ f ν) (p : C(Z, Y)) (n : ℕ) :
    homologyMap ((cocycleHom ν).app (fibrationLocalSystem k p y₀)) (-n) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (f.replacementPullbackMap p))) n := by
  rw [isDirectCocycle_iff, evaluatedChain_def, evaluatedChain_def] at h
  rw [fibrationHomologyMap_def, fibrationHomologyMap_def, cocycleHom_app]
  -- The complexes `D₀.complexFunctor.obj _` and `D₁.complexFunctor.obj _` are the twisted complexes
  -- of the region cocycles only by unfolding `complexFunctor_def` and `cocycle_def`, proved by
  -- `rfl`; rewriting them would change the types of the morphisms in the square, so the
  -- region-level square is supplied by `exact`.
  exact D₀.isAdapted.homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift
    D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated D₁.isSublevelSaturated D₀.isMorseSmale
    D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.eval_eq D₁.eval_eq f Γ₀.cellChainSystem Γ₁.cellChainSystem h
    p n

/-- **Direct cocycles and maps of homotopy pullbacks, for the given maps.** Let `ν` be a direct
cocycle for the map between evaluation maps induced by a map `j` over `Y` from `φ₀` to `φ₁`. Under
the comparisons of `D₀` and `D₁` for the maps `φ₀` and `φ₁`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), the map which `ν` induces on
DG Morse homology in degree `-n`, with coefficients in the DG local system of a map `p : Z → Y`,
corresponds to the map which `j` induces on the `n`-th homology of the homotopy pullbacks. The
region `W₁` need not be a sublevel region. -/
theorem IsDirectCocycle.homologyMap_cocycleHom_app_homotopyPullbackHomologyMap
    {j : MooreOverMap φ₀ φ₁} {ν : ContinuationCocycle D₀.cocycle D₁.cocycle}
    (h : Γ₀.IsDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) ν) (p : C(Z, Y)) (n : ℕ) :
    homologyMap ((cocycleHom ν).app (fibrationLocalSystem k p y₀)) (-n) ≫
        Γ₁.homotopyPullbackHomologyMap p n =
      Γ₀.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (j.replacementPullbackMap p))) n := by
  rw [homotopyPullbackHomologyMap_def, homotopyPullbackHomologyMap_def, ← Category.assoc,
    h.homologyMap_cocycleHom_app_fibrationHomologyMap, Category.assoc, Category.assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
    ← MooreOverMap.replacementPullbackMap_comp]
  exact congrArg _ (TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
    (f := TopCat.ofHom _) (g := TopCat.ofHom _)
    ((ofTrack_symm_comp_evalOverMap_homotopic D₀ D₁ j).replacementPullbackMap p).some n)

variable (Γ₀ Γ₁) (h₁ : D₁.IsSublevelRegion) (j : MooreOverMap φ₀ φ₁) (p : C(Z, Y)) (n : ℕ)

/-- **Direct maps are maps of total spaces**, over every commutative ring. Let `j` be a map over `Y`
from `φ₀` to `φ₁`, into a sublevel region. Under the fibration comparisons of `D₀` and `D₁`, for any
cell chains, the direct map of `j` on DG Morse homology in degree `-n`, with coefficients in the DG
local system of a map `p : Z → Y`, corresponds to the map on the `n`-th homology of the homotopy
pullbacks of `p` along the evaluation maps which is induced by `j` and the homotopies of the two
data. -/
@[reassoc]
theorem directHomologyMap_app_fibrationHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((evalOverMap D₀ D₁ j).replacementPullbackMap p))) n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.directHomologyMap_eq h₁]
  exact hν.homologyMap_cocycleHom_app_fibrationHomologyMap p n

/-- **Direct maps are maps of total spaces, for the given maps.** Let `j` be a map over `Y` from
`φ₀` to `φ₁`, into a sublevel region. Under the comparisons of `D₀` and `D₁` for the maps `φ₀` and
`φ₁` (`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), the direct map of `j`
corresponds to the map of homotopy pullbacks of `p : Z → Y` induced by `j`,
`(w, (z, γ)) ↦ (j w, (z, γ ⋆ τ w))`, where `τ w` are the paths of `j`. -/
@[reassoc]
theorem directHomologyMap_app_homotopyPullbackHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.homotopyPullbackHomologyMap p n =
      Γ₀.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (j.replacementPullbackMap p))) n := by
  obtain ⟨ν, hν⟩ := Γ₀.exists_isDirectCocycle Γ₁ (evalOverMap D₀ D₁ j) h₁
  rw [hν.directHomologyMap_eq h₁]
  exact hν.homologyMap_cocycleHom_app_homotopyPullbackHomologyMap p n

/-- **Direct maps are compatible with the maps to the homology of the total space** of a map
`p : Z → Y` (`TauCeti.DGMorseRegionDatum.CellChains.totalSpaceHomologyMap`): direct maps lie over
the total space. -/
@[reassoc (attr := simp)]
theorem directHomologyMap_app_totalSpaceHomologyMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.totalSpaceHomologyMap p n = Γ₀.totalSpaceHomologyMap p n := by
  rw [totalSpaceHomologyMap_def, totalSpaceHomologyMap_def,
    directHomologyMap_app_fibrationHomologyMap_assoc,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    MooreOverMap.proj_comp_pullbackSnd_comp_replacementPullbackMap]

/-- **When a direct map is an isomorphism**: for a map `j` over `Y` between sublevel regions, the
direct map with coefficients in the DG local system of `p : Z → Y` is an isomorphism in degree `-n`
if and only if `j` induces an isomorphism on the `n`-th homology of the homotopy pullbacks of `p`
along `φ₀` and `φ₁`. The second condition does not involve the data. -/
theorem isIso_directHomologyMap_app_iff (h₀ : D₀.IsSublevelRegion) :
    IsIso ((Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀)) ↔
      IsIso (homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (j.replacementPullbackMap p))) n) := by
  have := Γ₀.isIso_homotopyPullbackHomologyMap h₀ p n
  have := Γ₁.isIso_homotopyPullbackHomologyMap h₁ p n
  rw [← isIso_comp_right_iff _ (Γ₁.homotopyPullbackHomologyMap p n),
    directHomologyMap_app_homotopyPullbackHomologyMap, isIso_comp_left_iff]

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
        (TopCat.ofHom ((j.replacementPullbackMap p).comp
          (MooreReplacementPullback.incl p φ₀)))) n := by
  rw [pullbackHomologyIso_hom_comp_homologyMap_incl,
    ← homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    pullbackHomologyIso_hom_comp_homologyMap_incl_assoc]
  exact Γ₀.directHomologyMap_app_homotopyPullbackHomologyMap Γ₁ h₁ j p n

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
    directHomologyMap_app_pullbackHomologyIso_hom_comp_homologyMap_incl _ _ h₁ _ hp n h₀,
    homologyMap_normalizedCubicalChainComplex_map_comp_homologyMap,
    MooreOverMap.replacementPullbackMap_ofComp_comp_incl]

end Serre

end CellChains

namespace DirectMapDatum

variable [Subsingleton kˣ] {g : C(M, M')} {hg : MapsTo g W₀ W₁}
  {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))} (T : D₀.DirectMapDatum D₁ Hj)
  (p : C(Z, Y)) (n : ℕ)

/-- **The direct map between DG Morse data and the map of homotopy pullbacks.** Under the fibration
comparisons of `D₀` and `D₁`, for any cell chains `Γ₀` and `Γ₁` of the two data, the direct map of
`T` on DG Morse homology in degree `-n`, with coefficients in the DG local system of a map
`p : Z → Y`, corresponds to the map which the Morse–Smale map `ψ` of `T` and its homotopy `H` of
evaluation maps induce on the `n`-th homology of the homotopy pullbacks,
`(w, (z, γ)) ↦ (ψ w, (z, γ ⋆ H_w))`. -/
@[reassoc]
theorem homologyMap_hom_app_fibrationHomologyMap (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) :
    homologyMap (T.hom.app (fibrationLocalSystem k p y₀)) (-n) ≫ Γ₁.fibrationHomologyMap p n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom
          ((MooreOverMap.ofHomotopy _ T.evalHomotopy).replacementPullbackMap p))) n := by
  rw [hom_def]
  exact (T.isDirectCocycle Γ₀ Γ₁).homologyMap_cocycleHom_app_fibrationHomologyMap p n

/-- **The direct map between DG Morse data and the map of homotopy pullbacks, for the given maps.**
Under the comparisons of `D₀` and `D₁` for the maps `φ₀` and `φ₁`
(`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), for any cell chains `Γ₀` and
`Γ₁` of the two data, the direct map of `T` on DG Morse homology in degree `-n`, with coefficients
in the DG local system of a map `p : Z → Y`, corresponds to the map
`(w, (z, γ)) ↦ (g w, (z, γ ⋆ Hj_w))` on the `n`-th homology of the homotopy pullbacks. This map does
not involve the evaluation maps or the Morse–Smale map of the data. -/
@[reassoc]
theorem homologyMap_hom_app_homotopyPullbackHomologyMap (Γ₀ : D₀.CellChains) (Γ₁ : D₁.CellChains) :
    homologyMap (T.hom.app (fibrationLocalSystem k p y₀)) (-n) ≫
        Γ₁.homotopyPullbackHomologyMap p n =
      Γ₀.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom ((MooreOverMap.ofHomotopy _ Hj).replacementPullbackMap p))) n := by
  rw [hom_def]
  exact ((T.isDirectCocycle Γ₀ Γ₁).of_homotopic
    T.ofHomotopy_evalHomotopy_homotopic).homologyMap_cocycleHom_app_homotopyPullbackHomologyMap p n

end DirectMapDatum

end TauCeti.DGMorseRegionDatum
