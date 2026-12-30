/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PullbackResolution
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso

/-!
# Chains on the Latour cells of a DG Morse datum

Let `D` be a DG Morse datum (`TauCeti.DGMorseRegionDatum`) of a region `W` of a closed manifold, for
a map to a space `Y` with base point `y₀`, with coefficients in a commutative ring `k`. Its chain
system lives on the spaces of broken trajectories. **Cell chains** of `D`
(`TauCeti.DGMorseRegionDatum.CellChains`) are chains on the Latour cells, the compactified unstable
manifolds, whose boundaries are computed by the chain system of `D` and which represent fundamental
classes of the cells relative to their boundaries. They exist if and only if the chain system of `D`
extends to the Latour cells (`TauCeti.DGMorseRegionDatum.nonempty_cellChains_iff`). Over a ring with
units other than `1`, such as `ℤ`, they amount to orientations of the unstable manifolds inducing
the given fundamental classes of the trajectory spaces.

A point of the Latour cell of a critical point in `W` is a broken half-trajectory. Evaluated by the
map `θ : W → Y` of the datum, it is a point of the pullback `θ^* P_{y₀} Y` of the based path
fibration. So cell chains give chains on this pullback
(`TauCeti.DGMorseRegionDatum.CellChains.evaluatedChain`), one for each critical point in `W`, which
solve the cocycle equation of the Barraud–Cornea cocycle `m` of `D`. They define a map of DG left
modules over `C_*(Ω_{y₀} Y)`

`K_m → C_*(θ^* P_{y₀} Y)`.

When `W` is a union of path components of a strict sublevel of the Morse function
(`TauCeti.DGMorseRegionDatum.IsSublevelRegion`), this map is a quasi-isomorphism over every
commutative ring
(`TauCeti.DGMorseRegionDatum.CellChains.exists_differential_eq_and_linearCombination_add_eq`): it is
the fibration theorem for the inclusion of the base point. So the Barraud–Cornea cocycle is
determined, up to homotopy equivalence, by the space `W`, the map `θ` and the point `y₀`.

## Main definitions

* `TauCeti.DGMorseRegionDatum.CellChains`: cell chains of a datum.
* `TauCeti.DGMorseRegionDatum.IsSublevelRegion`: the region is a union of path components of a
  strict sublevel of the Morse function of the datum.
* `TauCeti.DGMorseRegionDatum.CellChains.evaluatedChain`: the chains on the pulled-back based path
  fibration.

## Main results

* `TauCeti.DGMorseRegionDatum.nonempty_cellChains_iff`: existence of cell chains.
* `TauCeti.DGMorseRegionDatum.CellChains.linearCombination_evaluatedChain`: the cocycle equation.
* `TauCeti.DGMorseRegionDatum.CellChains.exists_differential_eq_and_linearCombination_add_eq`: the
  evaluated chains resolve the chains on the pulled-back based path fibration.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS 80 (1994), 135–194.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W : Set M} {k : Type} [CommRing k]
  {Y : Type*} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y}

/-- **Cell chains of a DG Morse datum** `D`: a cell chain system on the Latour cells over the chain
system of `D`, which represents fundamental classes of the cells relative to their boundaries. -/
structure CellChains (D : DGMorseRegionDatum E φ y₀ k) where
  /-- The cell chain system on the Latour cells. -/
  cellChainSystem : CellChainSystem
    (U := fun x : criticalPoints 𝓘(ℝ, E) D.morseFunction ↦
      TopCat.of (D.isAdapted.morseLatourCell D.level x))
    (D.isAdapted.morseLatourCellComp D.level_ne) D.chainSystem
  exists_isRepresenting : ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) D.morseFunction,
      ((TopPair.ofSubset (X := TopCat.of (D.isAdapted.morseLatourCell D.level x))
        (D.isAdapted.morseLatourCellBoundary D.level x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ).toNat,
    (∀ x, IsFundamentalClassRel (ν x)) ∧
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) D.morseFunction ↦
          TopCat.of (D.isAdapted.morseLatourCell D.level x))
        (fun x ↦ D.isAdapted.morseLatourCellBoundary D.level x) cellChainSystem ν

variable {D : DGMorseRegionDatum E φ y₀ k}

variable (D) in
/-- The region of a DG Morse datum is a **sublevel region** if it is a union of path components of a
strict sublevel of the Morse function of the datum. -/
def IsSublevelRegion : Prop :=
  ∃ b : ℝ, W ⊆ {m | D.morseFunction m < b} ∧
    ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W

/-- A sublevel region is a union of path components of some strict sublevel. -/
theorem isSublevelRegion_iff : D.IsSublevelRegion ↔
    ∃ b : ℝ, W ⊆ {m | D.morseFunction m < b} ∧
      ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W :=
  Iff.rfl

/-- A DG Morse datum has cell chains if and only if its chain system extends to the Latour cells. -/
theorem nonempty_cellChains_iff :
    Nonempty D.CellChains ↔ D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem := by
  rw [D.isAdapted.extendsToLatourCells_iff]
  exact ⟨fun ⟨Γ, ν, hν, hΓ⟩ ↦ ⟨ν, hν, Γ, hΓ⟩, fun ⟨ν, hν, Γ, hΓ⟩ ↦ ⟨⟨Γ, ν, hν, hΓ⟩⟩⟩

namespace CellChains

variable [DecidablePred (· ∈ W)] (Γ : D.CellChains)

/-- **The evaluated chain** of a critical point `x` in the region: the push-forward of the chain of
the Latour cell of `x` along the evaluation of broken half-trajectories, a chain on the pullback of
the based path fibration along the evaluation map of the datum. -/
def evaluatedChain (x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    cubicalChainModule (MoorePathPullback D.eval y₀) Unit k :=
  (D.isAdapted.regionCellChainSystem D.isMorse D.subset_closure_range_level D.isSublevelSaturated
    D.level_ne Γ.cellChainSystem).evaluatedChain
      (D.isAdapted.regionCellEvaluation D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq) Unit x

/-- The evaluated chains of cell chains are those of the cell chain system of the region. -/
theorem evaluatedChain_def :
    Γ.evaluatedChain =
      (D.isAdapted.regionCellChainSystem D.isMorse D.subset_closure_range_level
        D.isSublevelSaturated D.level_ne Γ.cellChainSystem).evaluatedChain
          (D.isAdapted.regionCellEvaluation D.isMorse D.subset_closure_range_level
            D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq) Unit :=
  (rfl)

/-- The evaluated chain of `x` has dimension the Morse index of `x`. -/
theorem evaluatedChain_mem (x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    Γ.evaluatedChain x ∈ cubicalChainModuleGrading (MoorePathPullback D.eval y₀) Unit k
      (-(manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (x : M) : ℤ)) :=
  (D.isAdapted.regionCellChainSystem D.isMorse D.subset_closure_range_level D.isSublevelSaturated
    D.level_ne Γ.cellChainSystem).evaluatedChain_mem x

/-- **The evaluated chains solve the cocycle equation** of the Barraud–Cornea cocycle `m` of the
datum: `∑_y m x y · c y = ∂ c x`. -/
theorem linearCombination_evaluatedChain (x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W) :
    Finsupp.linearCombination (loopChainAlgebra Y y₀ k) Γ.evaluatedChain
        (D.cocycle.toRowFinite.m x) =
      cubicalChainModuleDifferential (MoorePathPullback D.eval y₀) Unit k (Γ.evaluatedChain x) :=
  D.isAdapted.linearCombination_evaluatedChain_regionCellEvaluation D.isMorse
    D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Unit
    Γ.cellChainSystem x

/-- **The evaluated chains resolve the chains on the pulled-back based path fibration**, over every
commutative ring: if the region is a sublevel region, every relative cycle `(c, w)` of the map of DG
left modules `∑ a_x · x ↦ ∑ a_x · c x` out of the free module twisted by the Barraud–Cornea cocycle
is a relative boundary, so this map is a quasi-isomorphism. -/
theorem exists_differential_eq_and_linearCombination_add_eq {Y : Type} [TopologicalSpace Y]
    {φ : C(W, Y)} {y₀ : Y} {D : DGMorseRegionDatum E φ y₀ k} (Γ : D.CellChains)
    (hD : D.IsSublevelRegion)
    (c : criticalPointsIn 𝓘(ℝ, E) D.morseFunction W →₀ loopChainAlgebra Y y₀ k)
    (w : cubicalChainModule (MoorePathPullback D.eval y₀) Unit k)
    (hc : rowFiniteTwistedDifferential (R := k) (A := loopChainAlgebra Y y₀ k)
      (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) k)
      (d := cubicalChainDifferential (MooreLoopSpace Y y₀) k) D.cocycle.toRowFinite.m c = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra Y y₀ k) Γ.evaluatedChain c =
      cubicalChainModuleDifferential (MoorePathPullback D.eval y₀) Unit k w) :
    ∃ c' w', rowFiniteTwistedDifferential (R := k) (A := loopChainAlgebra Y y₀ k)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) k)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) k) D.cocycle.toRowFinite.m c' = c ∧
      Finsupp.linearCombination (loopChainAlgebra Y y₀ k) Γ.evaluatedChain c' +
        cubicalChainModuleDifferential (MoorePathPullback D.eval y₀) Unit k w' = w := by
  obtain ⟨b, hWb, hWp⟩ := hD
  obtain ⟨ν, hν, hΓ⟩ := Γ.exists_isRepresenting
  refine exists_differential_eq_and_linearCombination_add_eq_of_coefficientPairing
    D.cocycle.toRowFinite (fun u w hu hw ↦ ?_) c w hc hw
  rw [evaluatedChain_def, ← D.isAdapted.regionFibrationComparison_def] at hw ⊢
  exact (D.isAdapted
    ).exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
    D.isMorse D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq
    _ Unit Γ.cellChainSystem hWb hWp (fun _ ↦ rfl) hν hΓ u w hu hw

end CellChains

end TauCeti.DGMorseRegionDatum
