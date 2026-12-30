/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.CellChains
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso
public import TauCeti.Topology.PathSpace.Moore.Track.Homotopy

/-!
# The fibration theorem for a DG Morse datum of a region

A DG Morse datum (`TauCeti.DGMorseRegionDatum`) of a region `W` of a closed manifold, for a map
`φ : W → Y`, contains a map `θ : W → Y` homotopic to `φ` which sends the critical points in `W` to
the base point `y₀`. Let `W` be a union of path components of a strict sublevel of the Morse
function of the datum. This file states the fibration theorem for a region
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting`) for such a
datum, over every commutative ring: the DG Morse homology of the datum with coefficients in the DG
local system of a map `p : Z → Y`, the chains on the homotopy fibre of `p` over `y₀`, is the
homology of the homotopy pullback of `θ` and `p`. The homotopy between `φ` and `θ` identifies it
with the homology of the homotopy pullback of the given map `φ` and `p`, which does not depend on
the datum.

The comparison uses cell chains of the datum (`TauCeti.DGMorseRegionDatum.CellChains`), chains of
the Latour cells which represent their fundamental classes, and is stated for all of them. A datum
does not record such chains. Over a ring whose only unit is `1` they exist, and some are chosen
here (`TauCeti.DGMorseRegionDatum.latourCellChains`), for all maps `p` and all degrees at once. The
comparisons for cell chains of different data carry the direct maps between data to maps of
homotopy pullbacks, as is proved in the file
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.Fibration`.

## Main definitions

* `TauCeti.DGMorseRegionDatum.latourCellChains`: the chosen cell chains, over a ring whose only
  unit is `1`.
* `TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`: the comparison of the DG Morse
  homology of the datum with the homology of the homotopy pullback, for given cell chains.
* `TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyIso`: the comparison, as an isomorphism.
* `TauCeti.DGMorseRegionDatum.CellChains.homotopyPullbackHomologyMap`: the comparison with the
  homology of the homotopy pullback of the given map `φ` and `p`.

## Main results

* `TauCeti.DGMorseRegionDatum.CellChains.homologyMap_complexFunctor_map_fibrationHomologyMap`: the
  comparison is natural in maps over `Y`.
* `TauCeti.DGMorseRegionDatum.CellChains.isIso_fibrationHomologyMap`: the comparison is an
  isomorphism, when the region is a sublevel region (`TauCeti.DGMorseRegionDatum.IsSublevelRegion`),
  a union of path components of a strict sublevel.
* `homologyMap_complexFunctor_map_homotopyPullbackHomologyMap` and
  `isIso_homotopyPullbackHomologyMap`, in the namespace `TauCeti.DGMorseRegionDatum.CellChains`: the
  same two statements for the comparison with the homotopy pullback of the given map.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W : Set M} {k : Type} [CommRing k]

section LatourCellChains

variable [Subsingleton kˣ] {Y : Type*} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y}
  (D : DGMorseRegionDatum E φ y₀ k)

/-- **The chosen cell chains of a DG Morse datum**, over a ring whose only unit is `1`: the chain
system of the datum then extends to the Latour cells
(`TauCeti.DGMorseRegionDatum.extendsToLatourCells`), so the datum has cell chains
(`TauCeti.DGMorseRegionDatum.nonempty_cellChains_iff`), and some are chosen. -/
def latourCellChains : D.CellChains :=
  (nonempty_cellChains_iff.2 D.extendsToLatourCells).some

end LatourCellChains

namespace CellChains

variable {Y : Type} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y} {D : DGMorseRegionDatum E φ y₀ k}
  (Γ : D.CellChains) [DecidablePred (· ∈ W)] {Z : Type} [TopologicalSpace Z]

/-- **The fibration comparison of a DG Morse datum on homology**, for cell chains `Γ` of the datum:
the map from the DG Morse homology of the datum in degree `-n`, with coefficients in the DG local
system of a map `p : Z → Y`, to the homology `H_n(W ×_Y Z')` of the homotopy pullback of the
evaluation map of the datum and `p`. It is the comparison of the region `W`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHomologyMap`) for the chains of `Γ`. -/
def fibrationHomologyMap (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n :=
  -- The source is the DG Morse complex of the region by definition of `complexFunctor`
  -- (`TauCeti.DGMorseRegionDatum.complexFunctor_obj`, proved by `rfl`).
  D.isAdapted.dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ.cellChainSystem p n

/-- The fibration comparison of a DG Morse datum for cell chains `Γ` is the comparison of its
region, for the chains of `Γ`. -/
theorem fibrationHomologyMap_def (p : C(Z, Y)) (n : ℕ) :
    Γ.fibrationHomologyMap p n =
      D.isAdapted.dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ.cellChainSystem p n :=
  (rfl)

/-- **Naturality of the fibration comparison of a DG Morse datum in maps over `Y`**: for a map
`l : Z → Z''` over `Y`, the map of DG Morse homology induced by the morphism of DG local systems of
`l` corresponds to the map which `l` induces on the homology of the homotopy pullbacks. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_fibrationHomologyMap {Z'' : Type} [TopologicalSpace Z'']
    {p : C(Z, Y)} {q : C(Z'', Y)} (l : C(Z, Z'')) (hl : q.comp l = p) (n : ℕ) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        Γ.fibrationHomologyMap q n =
      Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.mapOver D.eval l hl))) n :=
  -- `complexFunctor` is by definition the DG Morse complex functor of the region
  -- (`TauCeti.DGMorseRegionDatum.complexFunctor_def`, proved by `rfl`).
  D.isAdapted.homologyMap_dgMorseRegionComplexFunctor_map_dgMorseRegionFibrationHomologyMap
    D.isMorse D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale
    D.eval_eq Γ.cellChainSystem l hl n

/-- **The fibration comparison of a DG Morse datum for its given map** `φ : W → Y`, for cell chains
`Γ` of the datum: the comparison `TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`, with
values in the homology of the homotopy pullback `W ×_Y Z'` of the evaluation map of the datum and
`p`, followed by the map to the homology of the homotopy pullback of `φ` and `p` which the homotopy
between `φ` and the evaluation map induces. -/
def homotopyPullbackHomologyMap (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p φ))).homology n :=
  Γ.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
    (MooreReplacementPullback.homotopyEquivOfHomotopy p D.evalHomotopy.symm).toFun)) n

/-- The comparison of a DG Morse datum for its given map is the fibration comparison followed by the
map which the homotopy between the given map and the evaluation map induces. -/
theorem homotopyPullbackHomologyMap_def (p : C(Z, Y)) (n : ℕ) :
    Γ.homotopyPullbackHomologyMap p n = Γ.fibrationHomologyMap p n ≫
      homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
        (MooreReplacementPullback.homotopyEquivOfHomotopy p D.evalHomotopy.symm).toFun)) n :=
  (rfl)

/-- **Naturality in maps over `Y`** of the comparison of a DG Morse datum for its given map: for a
map `l : Z → Z''` over `Y`, the map of DG Morse homology induced by the morphism of DG local systems
of `l` corresponds to the map which `l` induces on the homology of the homotopy pullbacks. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_homotopyPullbackHomologyMap {Z'' : Type}
    [TopologicalSpace Z''] {p : C(Z, Y)} {q : C(Z'', Y)} (l : C(Z, Z'')) (hl : q.comp l = p)
    (n : ℕ) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        Γ.homotopyPullbackHomologyMap q n =
      Γ.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.mapOver φ l hl))) n := by
  rw [homotopyPullbackHomologyMap_def, homotopyPullbackHomologyMap_def,
    homologyMap_complexFunctor_map_fibrationHomologyMap_assoc, Category.assoc]
  simp only [← homologyMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
    MooreReplacementPullback.homotopyEquivOfHomotopy_toFun,
    MooreReplacementPullback.mapOver_comp_mapTrack]

variable (hD : D.IsSublevelRegion)

include hD

/-- **The fibration theorem for a DG Morse datum.** Let `W` be a sublevel region, a union of path
components of a strict sublevel of the Morse function of the datum. For all cell chains of the
datum, the fibration comparison is an isomorphism from its DG Morse homology, with coefficients in
the DG local system of a map `p : Z → Y`, to the homology of the homotopy pullback of `p` and the
evaluation map of the datum. -/
theorem isIso_fibrationHomologyMap (p : C(Z, Y)) (n : ℕ) : IsIso (Γ.fibrationHomologyMap p n) := by
  obtain ⟨b, hWb, hWp⟩ := isSublevelRegion_iff.1 hD
  obtain ⟨ν, hν, hΓ⟩ := Γ.exists_isRepresenting
  rw [fibrationHomologyMap_def]
  -- The source of the comparison is `D.complexFunctor.obj _`, which is the DG Morse complex of the
  -- region by `complexFunctor_obj` only up to `rfl`: rewriting it would change the type of the
  -- morphism, so the instance is supplied by `exact`.
  exact D.isAdapted.isIso_dgMorseRegionFibrationHomologyMap_of_isRepresenting D.isMorse
    D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq p
    Γ.cellChainSystem hWb hWp hν hΓ n

/-- **The DG Morse homology of a datum with coefficients in the DG local system of a map.** Let `W`
be a sublevel region, a union of path components of a strict sublevel of the Morse function of the
datum. For cell chains of the datum, the fibration comparison identifies the DG Morse homology of
the datum with coefficients in the DG local system of a map `p : Z → Y` with the homology of the
homotopy pullback of `p` and the evaluation map of the datum. -/
def fibrationHomologyIso (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n :=
  @asIso _ _ _ _ (Γ.fibrationHomologyMap p n) (Γ.isIso_fibrationHomologyMap hD p n)

/-- The isomorphism of the fibration theorem for a DG Morse datum is the fibration comparison. -/
@[simp]
theorem fibrationHomologyIso_hom (p : C(Z, Y)) (n : ℕ) :
    (Γ.fibrationHomologyIso hD p n).hom = Γ.fibrationHomologyMap p n :=
  (rfl)

/-- **The fibration theorem for a DG Morse datum and its given map.** Let `W` be a sublevel region,
a union of path components of a strict sublevel of the Morse function of the datum. For all cell
chains of the datum, the comparison for the given map is an isomorphism from its DG Morse homology,
with coefficients in the DG local system of a map `p : Z → Y`, to the homology of the homotopy
pullback of `p` and the given map `φ : W → Y`. -/
theorem isIso_homotopyPullbackHomologyMap (p : C(Z, Y)) (n : ℕ) :
    IsIso (Γ.homotopyPullbackHomologyMap p n) := by
  have := Γ.isIso_fibrationHomologyMap hD p n
  have := (MooreReplacementPullback.homotopyEquivOfHomotopy p
    D.evalHomotopy.symm).quasiIso_normalizedCubicalChainComplex_map (k := k)
  rw [homotopyPullbackHomologyMap_def]
  infer_instance

end CellChains

end TauCeti.DGMorseRegionDatum
