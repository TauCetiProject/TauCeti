/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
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
their values. In `directHomologyMap_app_fibrationHomologyMap_comp_replacementPullbackMap` they are
those along the given maps `φ₀` and `φ₁`, to which `θ₀` and `θ₁` are homotopic, and the lower map is
the one of `j` itself.

As the comparison of a sublevel region is an isomorphism, this determines the direct map. It is an
isomorphism if and only if `j` induces an isomorphism on the homology of the homotopy pullbacks, and
in particular if the map of homotopy pullbacks is a homotopy equivalence. Followed by the projection
`(w, (z, γ)) ↦ z`, the comparisons give maps from the DG Morse homology to the homology of `Z`, and
these are compatible with all direct maps.

These statements hold for all coefficient rings and all cell chains. For a ring whose only unit is
`1`, and the direct map defined by spaces of continuation trajectories, the first is
`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_fibrationHomologyMap`. Over `ℤ` the
vertical maps depend on the cell chains, as the direct map does: both change by the signs of the
orientations of the unstable manifolds.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `IsDirectCocycle.homologyMap_cocycleHom_app_fibrationHomologyMap`: the square, for a direct
  cocycle.
* `directHomologyMap_app_fibrationHomologyMap`: the square, for the direct map in homology.
* `directHomologyMap_app_fibrationHomologyMap_comp_replacementPullbackMap`: the square for the
  homotopy pullbacks along the given maps.
* `directHomologyMap_app_fibrationHomologyMap_comp_proj`: compatibility with the maps to the
  homology of `Z`.
* `isIso_directHomologyMap_app_iff`: when the direct map is an isomorphism.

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

/-- Following the tracks of a homotopy induces a quasi-isomorphism on the chains of the homotopy
pullbacks, since following them backwards gives a homotopy inverse. -/
private theorem quasiIso_map_replacementPullbackMap_ofTrack {k D Y Z : Type} [CommRing k]
    [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace Z] {θ θ' : C(D, Y)}
    (H : θ.Homotopy θ') (p : C(Z, Y)) : QuasiIso ((normalizedCubicalChainComplex k).map
      (TopCat.ofHom ((MooreOverMap.ofTrack H).replacementPullbackMap p))) := by
  have h := ((MooreOverMap.ofTrack H).replacementPullbackHomotopyEquiv (.ofTrack H.symm)
    (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H)
    (by simpa using MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H.symm)
    p).quasiIso_normalizedCubicalChainComplex_map (k := k)
  rwa [MooreOverMap.replacementPullbackHomotopyEquiv_toFun] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)}
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k}

variable (D₀ D₁) in
/-- The map between evaluation maps induced by `j`, followed by the homotopy of `D₁` backwards, is
homotopic to the homotopy of `D₀` followed backwards and then `j`. -/
theorem ofTrack_symm_comp_evalOverMap_homotopic (j : MooreOverMap φ₀ φ₁) :
    ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).comp (evalOverMap D₀ D₁ j)).Homotopic
      (j.comp (.ofTrack D₀.evalHomotopy.symm)) := by
  simpa only [evalOverMap_def, MooreOverMap.comp_assoc, MooreOverMap.id_comp] using
    (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack D₁.evalHomotopy).comp_left
      (j.comp (.ofTrack D₀.evalHomotopy.symm))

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
`φ₀` to `φ₁`, into a sublevel region. Compare the DG Morse homology of `D₀` and `D₁` with
the homology of the homotopy pullbacks of `p : Z → Y` along `φ₀` and `φ₁`, by the fibration
comparisons followed by the homotopies from the evaluation maps back to `φ₀` and `φ₁`. Then the
direct map of `j` corresponds to the map of homotopy pullbacks induced by `j`,
`(w, (z, γ)) ↦ (j w, (z, γ ⋆ τ w))`, where `τ w` are the paths of `j`. -/
@[reassoc]
theorem directHomologyMap_app_fibrationHomologyMap_comp_replacementPullbackMap :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom
            ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).replacementPullbackMap p))) n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom
            ((MooreOverMap.ofTrack D₀.evalHomotopy.symm).replacementPullbackMap p))) n ≫
        homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom (j.replacementPullbackMap p))) n := by
  rw [directHomologyMap_app_fibrationHomologyMap_assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
    ← MooreOverMap.replacementPullbackMap_comp]
  exact congrArg _ (TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex
    (f := TopCat.ofHom _) (g := TopCat.ofHom _)
    ((ofTrack_symm_comp_evalOverMap_homotopic D₀ D₁ j).replacementPullbackMap p).some n)

/-- **Direct maps lie over the total space.** The fibration comparison of a datum, followed by the
projection `(w, (z, γ)) ↦ z` of the homotopy pullback, maps the DG Morse homology with coefficients
in the DG local system of `p : Z → Y` to the homology of `Z`. All direct maps are compatible with
these maps. -/
@[reassoc]
theorem directHomologyMap_app_fibrationHomologyMap_comp_proj :
    (Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀) ≫
        Γ₁.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom ((MooreReplacement.proj p).comp
            (ContinuousMap.pullbackSnd D₁.eval (MooreReplacement.endpoint p))))) n =
      Γ₀.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom ((MooreReplacement.proj p).comp
            (ContinuousMap.pullbackSnd D₀.eval (MooreReplacement.endpoint p))))) n := by
  rw [directHomologyMap_app_fibrationHomologyMap_assoc, ← homologyMap_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, MooreOverMap.proj_comp_pullbackSnd_comp_replacementPullbackMap]

/-- **When a direct map is an isomorphism**: for a map `j` over `Y` between sublevel regions, the
direct map with coefficients in the DG local system of `p : Z → Y` is an isomorphism in degree `-n`
if and only if `j` induces an isomorphism on the `n`-th homology of the homotopy pullbacks of `p`
along `φ₀` and `φ₁`. The second condition does not involve the data. -/
theorem isIso_directHomologyMap_app_iff (h₀ : D₀.IsSublevelRegion) :
    IsIso ((Γ₀.directHomologyMap Γ₁ h₁ j (-n)).app (fibrationLocalSystem k p y₀)) ↔
      IsIso (homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (j.replacementPullbackMap p))) n) := by
  have := Γ₀.isIso_fibrationHomologyMap h₀ p n
  have := Γ₁.isIso_fibrationHomologyMap h₁ p n
  have := quasiIso_map_replacementPullbackMap_ofTrack (k := k) D₀.evalHomotopy.symm p
  have := quasiIso_map_replacementPullbackMap_ofTrack (k := k) D₁.evalHomotopy.symm p
  have h := Γ₀.directHomologyMap_app_fibrationHomologyMap_comp_replacementPullbackMap Γ₁ h₁ j p n
  rw [← isIso_comp_right_iff _ (Γ₁.fibrationHomologyMap p n ≫
    homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
      ((MooreOverMap.ofTrack D₁.evalHomotopy.symm).replacementPullbackMap p))) n), h,
    ← Category.assoc, isIso_comp_left_iff]

end CellChains

end TauCeti.DGMorseRegionDatum
