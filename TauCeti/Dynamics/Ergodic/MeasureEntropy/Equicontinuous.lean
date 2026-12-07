/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pinsker
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Measure entropy of equicontinuous systems

A map of a compact uniform space whose iterates are uniformly equicontinuous has
topological entropy zero, so by Goodwyn's inequality it has measure entropy zero for every
invariant weakly regular Borel probability
(`TauCeti.measureEntropy_eq_zero_of_uniformEquicontinuous`).
Such a system is therefore its own Pinsker factor. `1`-Lipschitz maps of compact pseudo-emetric
spaces, in particular isometries, are the main instance (`LipschitzWith.measureEntropy_eq_zero`,
`LipschitzWith.pinsker_eq`).
-/

public section

open MeasureTheory Set Dynamics

namespace TauCeti

variable {X : Type*} [UniformSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
  {T : X → X}

/-- A map of a compact uniform space with uniformly equicontinuous iterates has measure entropy
zero for every invariant weakly regular Borel probability. -/
theorem measureEntropy_eq_zero_of_uniformEquicontinuous (hT : MeasurePreserving T μ μ)
    (he : UniformEquicontinuous fun n : ℕ ↦ T^[n]) : measureEntropy μ T = 0 := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  -- Goodwyn's inequality bounds the measure entropy by the topological entropy, which vanishes.
  have h := measureEntropy_le_coverEntropy hT (by simpa using (he.uniformContinuous 1).continuous)
  rw [coverEntropy_eq_zero_of_uniformEquicontinuous he isCompact_univ.totallyBounded
    univ_nonempty] at h
  rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff] at h
  exact nonpos_iff_eq_zero.1 h

/-- The Pinsker σ-algebra of a map of a compact uniform space with uniformly equicontinuous
iterates and an invariant weakly regular Borel probability is the whole σ-algebra. -/
theorem pinsker_eq_of_uniformEquicontinuous (hT : MeasurePreserving T μ μ)
    (he : UniformEquicontinuous fun n : ℕ ↦ T^[n]) : pinsker T μ = ‹MeasurableSpace X› :=
  pinsker_eq_of_measureEntropy_eq_zero hT.quasiMeasurePreserving hT.measurable
    (measureEntropy_eq_zero_of_uniformEquicontinuous hT he)

end TauCeti

namespace LipschitzWith

open TauCeti

variable {X : Type*} [PseudoEMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
  {T : X → X}

/-- A `1`-Lipschitz map of a compact pseudo-emetric space has measure entropy zero for every
invariant weakly regular Borel probability. -/
theorem measureEntropy_eq_zero (hL : LipschitzWith 1 T) (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T = 0 :=
  measureEntropy_eq_zero_of_uniformEquicontinuous hT hL.uniformEquicontinuous_iterate

/-- The Pinsker σ-algebra of a `1`-Lipschitz map of a compact pseudo-emetric space with an
invariant weakly regular Borel probability is the whole σ-algebra. -/
theorem pinsker_eq (hL : LipschitzWith 1 T) (hT : MeasurePreserving T μ μ) :
    pinsker T μ = ‹MeasurableSpace X› :=
  pinsker_eq_of_uniformEquicontinuous hT hL.uniformEquicontinuous_iterate

end LipschitzWith
