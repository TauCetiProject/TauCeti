/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
-- Public so that importers find `μ.IsInvInvariant` for a Haar measure `μ` on `U(κ)`: a finite
-- left-invariant measure is inversion-invariant (an instance), and `U(κ)` is second countable.
public import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
-- Proof-only: the general linear group is a topological group, so inversion is measurable.
import Mathlib.Topology.Algebra.Group.Units
-- Proof-only: images of inversion-invariant measures under homomorphisms.
import TauCeti.MeasureTheory.Group.Measure
-- Proof-only: the fixer `H` is closed.
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# The image of Haar measure of `U(X₀)` in the split unitary group

Let `𝕜` be `ℝ` or `ℂ` and `ι = TauCeti.splitInclusion ϱ N` the embedding of the unitary group
`U(κ)` of `X₀ = 𝕜^κ` in the unitary group of the split form of `diag(1_κ, -N)`. Since `ι` is a
continuous homomorphism, the image `ι_* μ` of an inversion-invariant measure `μ` on `U(κ)` is
inversion-invariant. This applies to the Haar measure of the compact group `U(κ)`: instance search
finds its inversion-invariance through
`MeasureTheory.Measure.IsMulLeftInvariant.isInvInvariant_of_isFiniteMeasure`.

## Main results

* `TauCeti.isInvInvariant_map_splitInclusion`: `ι_* μ` is inversion-invariant for every
  inversion-invariant measure `μ` on `U(κ)` (an instance).
* `TauCeti.ae_map_splitInclusion_mem_besselH`: `ι_* μ` is carried by the fixer `H` of the basis
  vectors `e_a`, `e*_a` and `z`.
* `TauCeti.map_mul_right_map_splitInclusion`: if `μ` is right-invariant, then `ι_* μ` is invariant
  under right translation by `H`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean`, the inversion-invariance instance for
  `volume.map embedH`. There `𝕜 = ℂ`, `N = 1` and `μ` is the Haar measure; here `μ` is any
  inversion-invariant measure.
* `TauCeti.ae_map_splitInclusion_mem_besselH` and `TauCeti.map_mul_right_map_splitInclusion` are
  adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended
  from grh-lean), file `src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations
  `New.Floors.map_embedH_mconv_dirac` and `New.Floors.RealPlaceSizes.complexData`.
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The image of Haar measure of `U(X₀)` is inversion-invariant.** For an inversion-invariant
measure `μ` on `U(κ)`, such as its Haar measure, the image `ι_* μ` under the inclusion `ι` in the
split unitary group is invariant under inversion. -/
instance isInvInvariant_map_splitInclusion {N : 𝕜} [MeasurableSpace (unitaryGroup κ 𝕜)]
    [BorelSpace (unitaryGroup κ 𝕜)]
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    (μ : Measure (unitaryGroup κ 𝕜)) [μ.IsInvInvariant] :
    (μ.map (splitInclusion ϱ N)).IsInvInvariant :=
  Measure.isInvInvariant_map μ (continuous_splitInclusion ϱ N).measurable.aemeasurable

variable {N : 𝕜} [MeasurableSpace (unitaryGroup κ 𝕜)]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

/-- The image `ι_* μ` is carried by the fixer `H` of the basis vectors `e_a`, `e*_a` and `z`. -/
theorem ae_map_splitInclusion_mem_besselH [OpensMeasurableSpace (unitaryGroup κ 𝕜)]
    (μ : Measure (unitaryGroup κ 𝕜)) :
    ∀ᵐ h ∂μ.map (splitInclusion ϱ N), h ∈ besselH ϱ (middleGram (κ := κ) N) :=
  (ae_map_iff (continuous_splitInclusion ϱ N).measurable.aemeasurable
    (isClosed_floorFixingSubgroup _ _).measurableSet).2
      (.of_forall fun h ↦ splitInclusion_mem_floorFixingSubgroup N h)

/-- For `N` not a zero divisor, the image `ι_* μ` of a right-invariant measure `μ` on `U(κ)` is
invariant under right translation by the elements of `H`, since `H = ι(U(κ))`. -/
theorem map_mul_right_map_splitInclusion [BorelSpace (unitaryGroup κ 𝕜)] (hN : IsLeftRegular N)
    (μ : Measure (unitaryGroup κ 𝕜)) [μ.IsMulRightInvariant]
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselH ϱ (middleGram N)) :
    (μ.map (splitInclusion ϱ N)).map (· * s) = μ.map (splitInclusion ϱ N) := by
  rw [besselH, ← range_splitInclusion hN] at hs
  obtain ⟨u, rfl⟩ := hs
  have h_incl := (continuous_splitInclusion (κ := κ) ϱ N).measurable
  rw [Measure.map_map (measurable_mul_const _) h_incl]
  conv_rhs => rw [← map_mul_right_eq_self μ u, Measure.map_map h_incl (measurable_mul_const _)]
  congr 1 with h
  simp

end TauCeti
