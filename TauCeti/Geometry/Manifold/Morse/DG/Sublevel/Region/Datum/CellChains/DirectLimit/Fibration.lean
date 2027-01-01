/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectLimit
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains.DirectMap.Fibration

/-!
# The fibration comparison of a direct limit of regions

Let `W₀, W₁, …` be regions of closed manifolds with maps `φₙ : Wₙ → Y` to a based space and maps
`jₙ : Wₙ → Wₙ₊₁` over `Y` up to Moore paths. The direct limit of their DG Morse homologies
(`TauCeti.DGMorseRegionDatum.CellChains.directLimitHomology`) is defined over every commutative ring
`k`. This file compares it, for the coefficients in the DG local system `C_*(F')` of a map
`p : Z → Y`, with the homology of `Z`.

On the region `Wₙ` the comparison is the composite

`HMₘ(Wₙ; C_*(F')) → Hₘ(Wₙ ×_Y Z') → Hₘ(Z)`,

where `Z'` is the Moore-path replacement of `p`, the first map is the fibration comparison of the DG
Morse datum on `Wₙ` (`TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`), and the
second is induced by the projection. Direct maps are maps of total spaces, so these composites are
compatible with the direct maps of the `jₙ` and induce a map
`TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap` on the direct limit. It is
natural in `Z`, and compatible with the maps of direct limits induced by maps over `Y` between two
sequences of regions. In particular, the isomorphism between the direct limits for two choices of DG
Morse data and cell chains carries one comparison to the other.

Whether it is an isomorphism depends on the sequence and on `p`: the spaces `Wₙ ×_Y Z'` have to
exhaust `Z` in homology. For the finite approximations of the free loop space of a closed Riemannian
manifold at a free loop `γ₀`, which only see the path component of `γ₀`, this holds if
`p z ∈ pathComponent γ₀` for all `z`
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.isIso_fibrationHomologyMap`). For arbitrary `p`, the
direct limit is isomorphic to the homology of `p ⁻¹' pathComponent γ₀` instead of that of `Z`
(`TauCeti.Manifold.FreeLoopDGMorseCellSystem.fibrationHomologyIso`).

## Main definitions

* `TauCeti.DGMorseRegionDatum.CellChains.directLimitFibrationHomologyMap`: the comparison map.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.CellChains`:

* `toDirectLimitHomology_app_directLimitFibrationHomologyMap`: the comparison on the regions.
* `directLimitHomology_map_directLimitFibrationHomologyMap`: naturality in maps over `Y`.
* `directLimitHomologyMap_app_directLimitFibrationHomologyMap`: compatibility with the maps of
  direct limits induced by maps over `Y` between the regions.
* `directLimitHomologyIso_hom_app_directLimitFibrationHomologyMap`: independence of the data.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Chapter 13 (Propositions 13.2.3 and 13.2.5).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum.CellChains

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {k : Type} [CommRing k]
  {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] {N : ℕ → Type} [∀ n, TopologicalSpace (N n)]
  [∀ n, ChartedSpace (E n) (N n)] [∀ n, IsManifold 𝓘(ℝ, E n) ∞ (N n)] [∀ n, CompactSpace (N n)]
  [∀ n, T2Space (N n)] {W : ∀ n, Set (N n)} [∀ n, DecidablePred (· ∈ W n)]
  {φ : ∀ n, C(W n, Y)} {D : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}
  {Z : Type} [TopologicalSpace Z]

section Comparison

variable (Γ : ∀ n, (D n).CellChains) (h : ∀ n, (D n).IsSublevelRegion)
  (j : ∀ n, MooreOverMap (φ n) (φ (n + 1))) (p : C(Z, Y)) (m : ℕ)

/-- **The fibration comparison of a direct limit of regions.** For a map `p : Z → Y`, this is the
map from the direct limit of the DG Morse homologies of the regions `W n`, with coefficients in the
DG local system of `p` at `y₀`, to the homology of `Z`. On `W n` it is the comparison with the
homology of the homotopy pullback of `p` along `φ n`, followed by the projection to `Z`
(`toDirectLimitHomology_app_directLimitFibrationHomologyMap`). -/
def directLimitFibrationHomologyMap :
    (directLimitHomology Γ h j (-m)).obj (fibrationLocalSystem k p y₀) ⟶
      ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology m :=
  directLimitHomologyDescApp
    (fun n ↦ (Γ n).homotopyPullbackHomologyMap p m ≫
      homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
        ((MooreReplacement.proj p).comp
          (ContinuousMap.pullbackSnd (φ n) (MooreReplacement.endpoint p))))) m)
    fun _ ↦ directHomologyMap_app_homotopyPullbackHomologyMap_comp_proj _ _ _ _ p m

/-- On a region, the fibration comparison of the direct limit is the comparison of the DG Morse
datum with the homology of the homotopy pullback of `p`, followed by the map induced by the
projection to `Z`. -/
@[reassoc (attr := simp)]
theorem toDirectLimitHomology_app_directLimitFibrationHomologyMap (n : ℕ) :
    (toDirectLimitHomology Γ h j (-m) n).app (fibrationLocalSystem k p y₀) ≫
        directLimitFibrationHomologyMap Γ h j p m =
      (Γ n).homotopyPullbackHomologyMap p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
          ((MooreReplacement.proj p).comp
            (ContinuousMap.pullbackSnd (φ n) (MooreReplacement.endpoint p))))) m :=
  toDirectLimitHomology_app_descApp _ _ n

/-- **Naturality in maps over `Y`** of the fibration comparison: for a map `l : Z → Z'` over `Y`,
the map of direct limits induced by the morphism of DG local systems of `l` corresponds to the map
which `l` induces from the homology of `Z` to that of `Z'`. -/
@[reassoc]
theorem directLimitHomology_map_directLimitFibrationHomologyMap {Z' : Type} [TopologicalSpace Z']
    {q : C(Z', Y)} {p : C(Z, Y)} (l : C(Z, Z')) (hl : q.comp l = p) :
    (directLimitHomology Γ h j (-m)).map (fibrationLocalSystemMap k l hl) ≫
        directLimitFibrationHomologyMap Γ h j q m =
      directLimitFibrationHomologyMap Γ h j p m ≫
        homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) m := by
  refine directLimitHomology_obj_hom_ext fun n ↦ ?_
  have H := (toDirectLimitHomology Γ h j (-m) n).naturality_assoc
    (fibrationLocalSystemMap k (b := y₀) l hl) (directLimitFibrationHomologyMap Γ h j q m)
  rw [Functor.comp_map, homologyFunctor_map] at H
  have hl' : ((MooreReplacement.proj q).comp (ContinuousMap.pullbackSnd (φ n)
      (MooreReplacement.endpoint q))).comp (MooreReplacementPullback.mapOver (φ n) l hl) =
      l.comp ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd (φ n) (MooreReplacement.endpoint p))) :=
    ContinuousMap.ext fun y ↦ by simp
  rw [← H, toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap_assoc,
    homologyMap_complexFunctor_map_homotopyPullbackHomologyMap_assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
  rw [hl']

end Comparison

/-! ### Maps between sequences of regions -/

section Map

variable {E' : ℕ → Type*} [∀ n, NormedAddCommGroup (E' n)] [∀ n, NormedSpace ℝ (E' n)]
  [∀ n, FiniteDimensional ℝ (E' n)] {N' : ℕ → Type} [∀ n, TopologicalSpace (N' n)]
  [∀ n, ChartedSpace (E' n) (N' n)] [∀ n, IsManifold 𝓘(ℝ, E' n) ∞ (N' n)]
  [∀ n, CompactSpace (N' n)] [∀ n, T2Space (N' n)] {W' : ∀ n, Set (N' n)}
  [∀ n, DecidablePred (· ∈ W' n)] {φ' : ∀ n, C(W' n, Y)}
  {D' : ∀ n, DGMorseRegionDatum (E' n) (φ' n) y₀ k}
  (Γ : ∀ n, (D n).CellChains) (Γ' : ∀ n, (D' n).CellChains)
  (h : ∀ n, (D n).IsSublevelRegion) (h' : ∀ n, (D' n).IsSublevelRegion)
  {j : ∀ n, MooreOverMap (φ n) (φ (n + 1))} {j' : ∀ n, MooreOverMap (φ' n) (φ' (n + 1))}

/-- **Maps over `Y` between two sequences of regions are compatible with the fibration
comparisons**: the map of direct limits which they induce lies over the homology of `Z`. -/
@[reassoc (attr := simp)]
theorem directLimitHomologyMap_app_directLimitFibrationHomologyMap
    (i : ∀ n, MooreOverMap (φ n) (φ' n))
    (hi : ∀ n, ((i (n + 1)).comp (j n)).Homotopic ((j' n).comp (i n))) (p : C(Z, Y)) (m : ℕ) :
    (directLimitHomologyMap Γ Γ' h h' i hi (-m)).app (fibrationLocalSystem k p y₀) ≫
        directLimitFibrationHomologyMap Γ' h' j' p m =
      directLimitFibrationHomologyMap Γ h j p m := by
  refine directLimitHomology_obj_hom_ext fun n ↦ ?_
  rw [← NatTrans.comp_app_assoc, toDirectLimitHomology_comp_map, NatTrans.comp_app_assoc,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    toDirectLimitHomology_app_directLimitFibrationHomologyMap,
    directHomologyMap_app_homotopyPullbackHomologyMap_comp_proj]

end Map

/-- **The fibration comparison does not depend on the DG Morse data and the cell chains**: the
isomorphism between the direct limits for two choices of data on the same sequence of regions
carries one comparison to the other. -/
@[reassoc (attr := simp)]
theorem directLimitHomologyIso_hom_app_directLimitFibrationHomologyMap
    {D' : ∀ n, DGMorseRegionDatum (E n) (φ n) y₀ k}
    (Γ : ∀ n, (D n).CellChains) (Γ' : ∀ n, (D' n).CellChains)
    (h : ∀ n, (D n).IsSublevelRegion) (h' : ∀ n, (D' n).IsSublevelRegion)
    (j : ∀ n, MooreOverMap (φ n) (φ (n + 1))) (p : C(Z, Y)) (m : ℕ) :
    (directLimitHomologyIso Γ Γ' h h' j (-m)).hom.app (fibrationLocalSystem k p y₀) ≫
        directLimitFibrationHomologyMap Γ' h' j p m =
      directLimitFibrationHomologyMap Γ h j p m := by
  rw [directLimitHomologyIso_hom, directLimitHomologyMap_app_directLimitFibrationHomologyMap]

end TauCeti.DGMorseRegionDatum.CellChains
