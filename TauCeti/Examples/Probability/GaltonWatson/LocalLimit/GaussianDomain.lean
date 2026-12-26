/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.YuleSimon.Basic
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.Distributions.YuleSimon.Moments
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.LocalLimit.GaussianDomain

/-!
# Example: a critical BGW tree with offspring probabilities of order `k⁻³`

Let `ν` be the law on `ℕ` with `ν {0} = 1 / 2` and `ν {k} = 2 / (k (k + 1) (k + 2))` for `k ≥ 1`,
the mixture with equal weights of `δ₀` and the Yule–Simon law of shape `2`. It is critical, and its
variance is infinite since `k³ ν {k} → 2`. The number of vertices `|T|` of the
Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` satisfies
`n √(n log n) P(|T| = n) → 1 / √(2π)`, while the normalization `n^(3/2)` of a finite variance gives
the limit `0`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.GaltonWatsonGaussianDomain

/-- The offspring law `½ δ₀ + ½ YS(2)`, with `YS(2)` the Yule–Simon law of shape `2`. -/
noncomputable def halfYuleSimon : Measure ℕ :=
  (yuleSimonMeasure 2).atomMixture 0 unitInterval.half

/-- Unfolding `halfYuleSimon`. -/
theorem halfYuleSimon_def :
    halfYuleSimon = (yuleSimonMeasure 2).atomMixture 0 unitInterval.half :=
  (rfl)

instance : IsProbabilityMeasure halfYuleSimon := by
  have := isProbabilityMeasure_yuleSimonMeasure two_pos
  rw [halfYuleSimon_def]
  infer_instance

/-- `ν {k} = 2 / (k (k + 1) (k + 2))` for `k ≥ 1`. -/
theorem halfYuleSimon_real_singleton {k : ℕ} (hk : k ≠ 0) :
    halfYuleSimon.real {k} = 2 / (k * (k + 1) * (k + 2)) := by
  have := isProbabilityMeasure_yuleSimonMeasure two_pos
  rw [halfYuleSimon_def, atomMixture_real_singleton_of_ne _ hk.symm,
    yuleSimonMeasure_real_singleton two_pos, yuleSimonWeightReal_two_left, unitInterval.coe_half]
  ring

/-- `ν {0} = 1 / 2`. -/
theorem halfYuleSimon_real_singleton_zero : halfYuleSimon.real {0} = 1 / 2 := by
  have := isProbabilityMeasure_yuleSimonMeasure two_pos
  rw [halfYuleSimon_def, atomMixture_real_singleton, yuleSimonMeasure_real_singleton two_pos]
  simp

/-- The law charges `1`, so its span is `1`. -/
theorem offspringSpan_halfYuleSimon : halfYuleSimon.offspringSpan = 1 := by
  refine Nat.dvd_one.1 (offspringSpan_dvd fun h ↦ ?_)
  have h1 := halfYuleSimon_real_singleton one_ne_zero
  rw [measureReal_def, h] at h1
  norm_num at h1

/-- The law is critical. -/
theorem offspringMean_halfYuleSimon : halfYuleSimon.offspringMean = 1 := by
  have hmean : ∫ k : ℕ, (k : ℝ) ∂yuleSimonMeasure 2 = 2 := by
    rw [← integral_map (f := fun x : ℝ ↦ x) (φ := (Nat.cast : ℕ → ℝ)) .of_discrete (by fun_prop),
      integral_id_map_cast_yuleSimonMeasure one_lt_two]
    norm_num
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (yuleSimonMeasure 2) := by
    simpa only [pow_one] using (integrable_pow_yuleSimonMeasure_iff two_pos 1).2 (by norm_num)
  rw [halfYuleSimon_def, offspringMean_eq_ofReal_integral (Integrable.atomMixture hint 0 _),
    integral_atomMixture_of_eq_zero _ _ _ Nat.cast_zero, hmean]
  norm_num

/-- The variance is infinite. -/
theorem not_memLp_two_natCast_halfYuleSimon :
    ¬ MemLp (fun k : ℕ ↦ (k : ℝ)) 2 halfYuleSimon := by
  have hhalf : unitInterval.half ≠ 1 := fun h ↦ by simpa using congrArg Subtype.val h
  rw [memLp_two_iff_integrable_sq .of_discrete, halfYuleSimon_def,
    integrable_atomMixture_iff _ _ hhalf,
    integrable_pow_yuleSimonMeasure_iff two_pos]
  norm_num

/-- The point masses have order `k⁻³`. -/
theorem tendsto_pow_three_mul_halfYuleSimon_real_singleton :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * halfYuleSimon.real {k}) atTop (𝓝 2) := by
  have h (c : ℝ) : Tendsto (fun k : ℕ ↦ (k : ℝ) / (k + c)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop c
  have hlim := ((h 1).mul (h 2)).const_mul 2
  rw [mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  rw [halfYuleSimon_real_singleton hk]
  field_simp

/-- **The size of the tree**: `n √(n log n) P(|T| = n) → 1 / √(2π)`. -/
example :
    Tendsto (fun n : ℕ ↦ n * √(n * Real.log n) *
        (bgwLaw halfYuleSimon).real {T : LocallyFiniteTree | T.vertexCount = n})
      atTop (𝓝 (√(2 * Real.pi))⁻¹) := by
  have h := tendsto_bgwLaw_vertexCount_of_tendsto_pow_three_mul_singleton halfYuleSimon
    offspringMean_halfYuleSimon (C := 2) two_ne_zero
    tendsto_pow_three_mul_halfYuleSimon_real_singleton
  simpa only [NNReal.coe_ofNat, mul_comm Real.pi] using h

/-- With the normalization `n^(3/2)` of a finite variance the limit is `0`. -/
example :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (bgwLaw halfYuleSimon).real {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)})
      atTop (𝓝 0) := by
  have h := tendsto_bgwLaw_vertexCount halfYuleSimon offspringMean_halfYuleSimon
  rw [variance_of_not_memLp .of_discrete not_memLp_two_natCast_halfYuleSimon,
    offspringSpan_halfYuleSimon] at h
  simpa using h

end TauCeti.Examples.GaltonWatsonGaussianDomain
