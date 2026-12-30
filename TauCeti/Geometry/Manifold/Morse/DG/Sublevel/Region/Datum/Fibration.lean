/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso
public import TauCeti.Topology.PathSpace.Moore.Track.Homotopy

/-!
# The fibration theorem for a DG Morse datum of a region

A DG Morse datum (`TauCeti.DGMorseRegionDatum`) of a region `W` of a closed manifold, for a map `φ :
W → Y`, contains a map `θ : W → Y` homotopic to `φ` which sends the critical points in `W` to the
base point `y₀`. Let `W` be a union of path components of a strict sublevel of the Morse function of
the datum. This file states the fibration theorem for a region
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting`) for such a
datum, over a ring whose only unit is `1`: the DG Morse homology of the datum with coefficients in
the DG local system of a map `p : Z → Y`, the chains on the homotopy fibre of `p` over `y₀`, is the
homology of the homotopy pullback of `θ` and `p`. The homotopy between `φ` and `θ` identifies it
with the homology of the homotopy pullback of the given map `φ` and `p`, which does not depend on
the datum.

The comparison uses chains of the Latour cells which represent their fundamental classes. A datum
does not record such chains. They are chosen here, for all maps `p` and all degrees at once, so that
the comparisons of different data can be related: they carry the direct maps between data to maps of
homotopy pullbacks, as is proved in the file
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap.Fibration`.

## Main definitions

* `TauCeti.DGMorseRegionDatum.latourChainSystem`: the chosen chains of the Latour cells.
* `TauCeti.DGMorseRegionDatum.fibrationHomologyMap`: the comparison of the DG Morse homology of the
  datum with the homology of the homotopy pullback.
* `TauCeti.DGMorseRegionDatum.fibrationHomologyIso`: the comparison, as an isomorphism.
* `TauCeti.DGMorseRegionDatum.homotopyPullbackHomologyMap`: the comparison with the homology of the
  homotopy pullback of the given map `φ` and `p`.

## Main results

* `TauCeti.DGMorseRegionDatum.exists_isRepresenting_latourChainSystem`: the chosen chains represent
  fundamental classes.
* `TauCeti.DGMorseRegionDatum.homologyMap_complexFunctor_map_fibrationHomologyMap`: the comparison
  is natural in maps over `Y`.
* `TauCeti.DGMorseRegionDatum.isIso_fibrationHomologyMap`: the comparison is an isomorphism, when
  the region is a union of path components of a strict sublevel.
* `TauCeti.DGMorseRegionDatum.homologyMap_complexFunctor_map_homotopyPullbackHomologyMap`,
  `TauCeti.DGMorseRegionDatum.isIso_homotopyPullbackHomologyMap`: the same two statements for the
  comparison with the homotopy pullback of the given map.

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
  [T2Space M] {W : Set M} {k : Type} [CommRing k] [Subsingleton kˣ]

section LatourChainSystem

variable {Y : Type*} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y} (D : DGMorseRegionDatum E φ y₀ k)

/-- Over a ring whose only unit is `1`, some cell chain system on the Latour cells of a DG Morse
datum represents fundamental classes of the cells relative to their boundaries. -/
private theorem exists_cellChainSystem_isRepresenting :
    ∃ (Γ : CellChainSystem (D.isAdapted.morseLatourCellComp D.level_ne) D.chainSystem)
      (ν : ∀ x : criticalPoints 𝓘(ℝ, E) D.morseFunction, ((TopPair.ofSubset
        (X := TopCat.of (D.isAdapted.morseLatourCell D.level x))
          (D.isAdapted.morseLatourCellBoundary D.level x)).cubicalChainComplex k).homology
            (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ).toNat),
      (∀ x, IsFundamentalClassRel (ν x)) ∧ CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) D.morseFunction ↦
          TopCat.of (D.isAdapted.morseLatourCell D.level x))
        (fun x ↦ D.isAdapted.morseLatourCellBoundary D.level x) Γ ν := by
  obtain ⟨μ, hμ, hSμ⟩ := (D.isAdapted.representsFundamentalClasses_iff D.level_ne).1
    D.representsFundamentalClasses
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    D.isMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units D.isMorse D.level_ne
      D.subset_closure_range_level k hμ hSμ
  exact ⟨Γ, ν, hν, hΓ⟩

/-- **The chains of the Latour cells of a DG Morse datum**, over a ring whose only unit is `1`: a
chosen cell chain system over the chain system of the datum, representing fundamental classes of the
Latour cells relative to their boundaries
(`TauCeti.DGMorseRegionDatum.exists_isRepresenting_latourChainSystem`). -/
def latourChainSystem :
    CellChainSystem (D.isAdapted.morseLatourCellComp D.level_ne) D.chainSystem :=
  D.exists_cellChainSystem_isRepresenting.choose

/-- The chains of the Latour cells of a DG Morse datum represent fundamental classes. -/
theorem exists_isRepresenting_latourChainSystem :
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) D.morseFunction, ((TopPair.ofSubset
        (X := TopCat.of (D.isAdapted.morseLatourCell D.level x))
          (D.isAdapted.morseLatourCellBoundary D.level x)).cubicalChainComplex k).homology
            (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧ CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) D.morseFunction ↦
          TopCat.of (D.isAdapted.morseLatourCell D.level x))
        (fun x ↦ D.isAdapted.morseLatourCellBoundary D.level x) D.latourChainSystem ν :=
  D.exists_cellChainSystem_isRepresenting.choose_spec

end LatourChainSystem

variable {Y : Type} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y} (D : DGMorseRegionDatum E φ y₀ k)
  [DecidablePred (· ∈ W)] {Z : Type} [TopologicalSpace Z]

/-- **The fibration comparison of a DG Morse datum on homology**, over a ring whose only unit is
`1`: the map from the DG Morse homology of the datum in degree `-n`, with coefficients in the DG
local system of a map `p : Z → Y`, to the homology `H_n(W ×_Y Z')` of the homotopy pullback of the
evaluation map of the datum and `p`. It is the comparison of the region `W`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHomologyMap`) for the chains
`TauCeti.DGMorseRegionDatum.latourChainSystem` of the Latour cells. -/
def fibrationHomologyMap (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n :=
  -- The source is the DG Morse complex of the region by definition of `complexFunctor`
  -- (`TauCeti.DGMorseRegionDatum.complexFunctor_obj`, proved by `rfl`).
  D.isAdapted.dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq D.latourChainSystem p n

/-- The fibration comparison of a DG Morse datum is the comparison of its region, for the chains of
its Latour cells. -/
theorem fibrationHomologyMap_def (p : C(Z, Y)) (n : ℕ) :
    D.fibrationHomologyMap p n =
      D.isAdapted.dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq D.latourChainSystem p n :=
  (rfl)

/-- **Naturality of the fibration comparison of a DG Morse datum in maps over `Y`**: for a map
`l : Z → Z''` over `Y`, the map of DG Morse homology induced by the morphism of DG local systems of
`l` corresponds to the map which `l` induces on the homology of the homotopy pullbacks. -/
@[reassoc]
theorem homologyMap_complexFunctor_map_fibrationHomologyMap {Z'' : Type} [TopologicalSpace Z'']
    {p : C(Z, Y)} {q : C(Z'', Y)} (l : C(Z, Z'')) (hl : q.comp l = p) (n : ℕ) :
    homologyMap (D.complexFunctor.map (fibrationLocalSystemMap k l hl)) (-n) ≫
        D.fibrationHomologyMap q n =
      D.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.mapOver D.eval l hl))) n :=
  -- `complexFunctor` is by definition the DG Morse complex functor of the region
  -- (`TauCeti.DGMorseRegionDatum.complexFunctor_def`, proved by `rfl`).
  D.isAdapted.homologyMap_dgMorseRegionComplexFunctor_map_dgMorseRegionFibrationHomologyMap
    D.isMorse D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale
    D.eval_eq D.latourChainSystem l hl n

/-- **The fibration comparison of a DG Morse datum for its given map** `φ : W → Y`, over a ring
whose only unit is `1`: the comparison `TauCeti.DGMorseRegionDatum.fibrationHomologyMap`, with
values in the homology of the homotopy pullback `W ×_Y Z'` of the evaluation map of the datum and
`p`, followed by the map to the homology of the homotopy pullback of `φ` and `p` which the homotopy
between `φ` and the evaluation map induces. -/
def homotopyPullbackHomologyMap (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p φ))).homology n :=
  D.fibrationHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom
    (MooreReplacementPullback.homotopyEquivOfHomotopy p D.evalHomotopy.symm).toFun)) n

/-- The comparison of a DG Morse datum for its given map is the fibration comparison followed by the
map which the homotopy between the given map and the evaluation map induces. -/
theorem homotopyPullbackHomologyMap_def (p : C(Z, Y)) (n : ℕ) :
    D.homotopyPullbackHomologyMap p n = D.fibrationHomologyMap p n ≫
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
        D.homotopyPullbackHomologyMap q n =
      D.homotopyPullbackHomologyMap p n ≫ homologyMap ((normalizedCubicalChainComplex k).map
        (TopCat.ofHom (MooreReplacementPullback.mapOver φ l hl))) n := by
  rw [homotopyPullbackHomologyMap_def, homotopyPullbackHomologyMap_def,
    homologyMap_complexFunctor_map_fibrationHomologyMap_assoc, Category.assoc, ← homologyMap_comp,
    ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
    ← TopCat.ofHom_comp, MooreReplacementPullback.homotopyEquivOfHomotopy_toFun,
    MooreReplacementPullback.homotopyEquivOfHomotopy_toFun,
    MooreReplacementPullback.mapOver_comp_mapTrack]

variable {b : ℝ} (hWb : W ⊆ {m | D.morseFunction m < b})
  (hWp : ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W)

include hWb hWp

/-- **The fibration theorem for a DG Morse datum.** Let `W` be a union of path components of a
strict sublevel of the Morse function of the datum. Over a ring whose only unit is `1`, the
fibration comparison of the datum is an isomorphism from its DG Morse homology, with coefficients in
the DG local system of a map `p : Z → Y`, to the homology of the homotopy pullback of `p` and the
evaluation map of the datum. -/
theorem isIso_fibrationHomologyMap (p : C(Z, Y)) (n : ℕ) : IsIso (D.fibrationHomologyMap p n) := by
  obtain ⟨ν, hν, hΓ⟩ := D.exists_isRepresenting_latourChainSystem
  rw [fibrationHomologyMap_def]
  -- The source of the comparison is `D.complexFunctor.obj _`, which is the DG Morse complex of the
  -- region by `complexFunctor_obj` only up to `rfl`: rewriting it would change the type of the
  -- morphism, so the instance is supplied by `exact`.
  exact D.isAdapted.isIso_dgMorseRegionFibrationHomologyMap_of_isRepresenting D.isMorse
    D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq p
    D.latourChainSystem hWb hWp hν hΓ n

/-- **The DG Morse homology of a datum with coefficients in the DG local system of a map.** Let `W`
be a union of path components of a strict sublevel of the Morse function of the datum. Over a ring
whose only unit is `1`, the fibration comparison identifies the DG Morse homology of the datum with
coefficients in the DG local system of a map `p : Z → Y` with the homology of the homotopy pullback
of `p` and the evaluation map of the datum. -/
def fibrationHomologyIso (p : C(Z, Y)) (n : ℕ) :
    (D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n :=
  @asIso _ _ _ _ (D.fibrationHomologyMap p n) (D.isIso_fibrationHomologyMap hWb hWp p n)

/-- The isomorphism of the fibration theorem for a DG Morse datum is the fibration comparison. -/
@[simp]
theorem fibrationHomologyIso_hom (p : C(Z, Y)) (n : ℕ) :
    (D.fibrationHomologyIso hWb hWp p n).hom = D.fibrationHomologyMap p n :=
  (rfl)

/-- **The fibration theorem for a DG Morse datum and its given map.** Let `W` be a union of path
components of a strict sublevel of the Morse function of the datum. Over a ring whose only unit is
`1`, the comparison of the datum is an isomorphism from its DG Morse homology, with coefficients in
the DG local system of a map `p : Z → Y`, to the homology of the homotopy pullback of `p` and the
given map `φ : W → Y`. -/
theorem isIso_homotopyPullbackHomologyMap (p : C(Z, Y)) (n : ℕ) :
    IsIso (D.homotopyPullbackHomologyMap p n) := by
  have := D.isIso_fibrationHomologyMap hWb hWp p n
  have := (MooreReplacementPullback.homotopyEquivOfHomotopy p
    D.evalHomotopy.symm).quasiIso_normalizedCubicalChainComplex_map (k := k)
  rw [homotopyPullbackHomologyMap_def]
  infer_instance

end TauCeti.DGMorseRegionDatum
