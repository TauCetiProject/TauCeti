/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pinsker
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Entropy.Equicontinuous

/-!
# Zero-entropy systems and isometries

A probability-preserving system of measure entropy zero is its own Pinsker factor: its Pinsker
σ-algebra is the whole σ-algebra (`TauCeti.pinsker_eq_of_measureEntropy_eq_zero`). By Goodwyn's
inequality and the vanishing of the topological entropy of isometries, an isometry of a compact
metric space has measure entropy zero for every invariant weakly regular Borel probability
(`Isometry.measureEntropy_eq_zero`). Irrational rotations of the circle are thus ergodic systems
whose Pinsker σ-algebra is everything.
-/

public section

open MeasureTheory Set Dynamics

namespace TauCeti

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- A system of measure entropy zero is its own Pinsker factor: its Pinsker σ-algebra is the
whole σ-algebra. -/
theorem pinsker_eq_of_measureEntropy_eq_zero (hT : MeasurePreserving T μ μ)
    (hz : measureEntropy μ T = 0) : pinsker T μ = mX := by
  refine le_antisymm pinsker_le ?_
  simpa only [MeasurableSpace.comap_id] using
    (IsFactorMap.id T μ).comap_le_pinsker_of_measureEntropy_eq_zero hT.quasiMeasurePreserving
      hT.measurable hz

/-- The identity is its own Pinsker factor. -/
theorem pinsker_id : pinsker id μ = mX :=
  pinsker_eq_of_measureEntropy_eq_zero (.id μ) measureEntropy_id

end TauCeti

namespace Isometry

open TauCeti

variable {X : Type*} [PseudoEMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
  {T : X → X}

/-- An isometry of a compact pseudo-emetric space has measure entropy zero for every invariant
weakly regular Borel probability: by Goodwyn's inequality it is at most the topological entropy,
which vanishes. -/
theorem measureEntropy_eq_zero (hiso : Isometry T) (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T = 0 := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have h := measureEntropy_le_coverEntropy hT hiso.continuous
  rw [coverEntropy_univ_eq_zero_of_isometry hiso] at h
  rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff] at h
  exact nonpos_iff_eq_zero.1 h

/-- The Pinsker σ-algebra of an isometry of a compact pseudo-emetric space with an invariant
weakly regular Borel probability is the whole σ-algebra. -/
theorem pinsker_eq (hiso : Isometry T) (hT : MeasurePreserving T μ μ) :
    pinsker T μ = ‹MeasurableSpace X› :=
  pinsker_eq_of_measureEntropy_eq_zero hT (hiso.measureEntropy_eq_zero hT)

end Isometry
