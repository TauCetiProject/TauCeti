/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Packing
public import TauCeti.Dynamics.HardSphere.GrandCanonical.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# The grand canonical ensemble of hard spheres in a finite volume

In a flat position space `X` of dimension `d` with injectivity radius `ρ`, no more than
`K ≥ vol(X) / (ω_d (ε/2)^d)` hard spheres of diameter `0 < ε ≤ 2ρ` have room
(`HardSphere.hardCoreSet_eq_empty_of_volume_div_lt`). So the partition function is a finite sum, and
the number of particles in the grand canonical ensemble is at most `K`. For `ε = 0` this fails
when `f` is almost everywhere measurable with `0 < ∫ f < ∞` and the activity is positive: then the
number of particles has a Poisson law with a positive mean.

## Main results

* `TauCeti.HardSphere.partitionFunction_eq_sum_of_volume_div_le`: the partition function is a finite
  sum.
* `TauCeti.HardSphere.ae_fst_le_grandCanonical_of_volume_div_le`: the number of particles is at most
  `K`.

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, §1.1.
-/

public section

open Function Set MeasureTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d : ℕ} {X V : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] [MeasureSpace V] {ε : ℝ} {K : ℕ}

/-- **In a finite volume the partition function is a finite sum.** Let `0 < ε ≤ 2ρ`, with `ρ` the
injectivity radius, and let `K` be at least the total volume divided by the volume of a ball of
radius `ε / 2`. Then the terms with more than `K` particles vanish. -/
theorem partitionFunction_eq_sum_of_volume_div_le (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε ≤ 2 * radius d X)
    (hK : volume (univ : Set X) / (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) ≤ K) (μ : ℝ≥0)
    (f : X × V → ℝ≥0∞) :
    partitionFunction ε μ f = ∑ N ∈ Finset.range (K + 1),
      (μ : ℝ≥0∞) ^ N / N ! * ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) := by
  rw [partitionFunction_def]
  refine tsum_eq_sum fun N hN ↦ ?_
  have hKN : K < N := Nat.lt_of_succ_le (by simpa using hN)
  rw [hardCoreSet_eq_empty_of_volume_div_lt hε hρ (hK.trans_lt (by exact_mod_cast hKN))]
  simp

/-- In a finite volume the number of particles is bounded: for `0 < ε ≤ 2ρ` there are almost surely
at most `K` particles, if `K` is at least the total volume divided by the volume of a ball of
radius `ε / 2`. -/
theorem ae_fst_le_grandCanonical_of_volume_div_le (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε ≤ 2 * radius d X)
    (hK : volume (univ : Set X) / (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) ≤ K) (μ : ℝ≥0)
    (f : X × V → ℝ≥0∞) : ∀ᵐ p ∂grandCanonical ε μ f, p.1 ≤ K := by
  rw [grandCanonical_def, Measure.ae_sum_iff]
  intro N
  rw [(measurableEmbedding_sigmaMk N).ae_map_iff]
  by_cases hN : N ≤ K
  · exact .of_forall fun _ ↦ hN
  · have h0 : (fun Z : Fin N → X × V ↦ grandCanonicalDensity ε μ f N Z / N !) = 0 := by
      ext Z
      simp [grandCanonicalDensity_def,
        hardCoreSet_eq_empty_of_volume_div_lt hε hρ (hK.trans_lt (by exact_mod_cast not_le.1 hN))]
    rw [h0, withDensity_zero]
    exact ae_zero.symm ▸ Filter.eventually_bot

end TauCeti.HardSphere
