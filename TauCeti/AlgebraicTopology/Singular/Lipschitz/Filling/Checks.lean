/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Filling.Volume
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Checks

/-!
# Degree-one filling volume

The augmentation of a Lipschitz zero-chain is its total coefficient. Every boundary has
augmentation zero, so a single point cannot bound. Zero-chain mass detects all nonzero
chains at threshold one. Together these give the degree-one filling function of a nonempty
space.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set
open scoped ENNReal Simplicial

universe u

namespace TauCeti.TopCat

open TauCeti.Convexity.StdSimplex

section Chains

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- An individual point does not bound a Lipschitz one-chain. -/
theorem not_lipschitzChainFillings_nonempty_lipschitzPointChain (y : Y) :
    ¬ (lipschitzChainFillings (lipschitzPointChain y)).Nonempty := by
  rintro ⟨c, hc⟩
  have h := lipschitzZeroChainAugmentation_boundary c
  rw [mem_lipschitzChainFillings_iff.1 hc, lipschitzZeroChainAugmentation_lipschitzPointChain] at h
  exact one_ne_zero h

end Chains

variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The filling volume of an individual point is infinite. -/
@[simp] theorem lipschitzChainFillingVolume_lipschitzPointChain (y : Y) :
    lipschitzChainFillingVolume (lipschitzPointChain y) = ⊤ :=
  (lipschitzChainFillingVolume_eq_top_iff _).2
    (not_lipschitzChainFillings_nonempty_lipschitzPointChain y)

/-- A mass allowance of at least one admits a nonbounding zero-cycle in a nonempty space. -/
theorem lipschitzFillingVolumeFunction_zero_eq_top [Nonempty Y] {V : ℝ≥0∞} (hV : 1 ≤ V) :
    lipschitzFillingVolumeFunction Y 0 V = ⊤ := by
  let y : Y := Classical.choice inferInstance
  apply lipschitzFillingVolumeFunction_eq_top_of_no_filling
    (c := lipschitzPointChain y) ?_ (by simpa using hV)
    (not_lipschitzChainFillings_nonempty_lipschitzPointChain y)
  simp

/-- A mass allowance below one admits only the zero chain in degree zero. -/
theorem lipschitzFillingVolumeFunction_zero_eq_zero {V : ℝ≥0∞} (hV : V < 1) :
    lipschitzFillingVolumeFunction Y 0 V = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [lipschitzFillingVolumeFunction_def]
  refine iSup_le fun c ↦ iSup_le fun _ ↦ iSup_le fun hc ↦ ?_
  have hz : c = 0 := by
    by_contra hne
    exact hV.not_ge ((one_le_lipschitzSingularChainMass_zero_dim_of_ne_zero hne).trans hc)
  rw [hz, lipschitzChainFillingVolume_zero]

end TauCeti.TopCat
