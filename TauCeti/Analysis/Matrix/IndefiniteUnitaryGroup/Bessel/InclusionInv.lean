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

/-!
# The image of Haar measure of `U(X₀)` in the split unitary group is inversion-invariant

Let `𝕜` be `ℝ` or `ℂ` and `ι = TauCeti.splitInclusion ϱ N` the embedding of the unitary group
`U(κ)` of `X₀ = 𝕜^κ` in the unitary group of the split form of `diag(1_κ, -N)`. Since `ι` is a
continuous homomorphism, the image `ι_* μ` of an inversion-invariant measure `μ` on `U(κ)` is
inversion-invariant. This applies to the Haar measure of the compact group `U(κ)`: instance search
finds its inversion-invariance through
`MeasureTheory.Measure.IsMulLeftInvariant.isInvInvariant_of_isFiniteMeasure`.

## Main results

* `TauCeti.isInvInvariant_map_splitInclusion`: `ι_* μ` is inversion-invariant for every
  inversion-invariant measure `μ` on `U(κ)` (an instance).

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean`, the inversion-invariance instance for
  `volume.map embedH`. There `𝕜 = ℂ`, `N = 1` and `μ` is the Haar measure; here `μ` is any
  inversion-invariant measure.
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

end TauCeti
