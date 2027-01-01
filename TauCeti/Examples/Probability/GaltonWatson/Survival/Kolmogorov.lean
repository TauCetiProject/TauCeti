/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Stable
public import TauCeti.Probability.GaltonWatson.Survival.Basic
public import Mathlib.Probability.Distributions.Geometric
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.GeometricOffspring
import TauCeti.Probability.GaltonWatson.Survival.Stable
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: survival of critical Galton–Watson processes

Worked cases of Kolmogorov's estimate `n P(Z n > 0) → 2 / σ²`, which is
`MeasureTheory.Measure.IsGaltonWatson.tendsto_mul_measure_pos`, for an offspring law of mean one
and variance `σ² ∈ [0, ∞]`.

* Geometric offspring with masses `2 ^ (-(k + 1))`: `σ² = 2`, and `P(Z n > 0) = 1 / (n + 1)`
  exactly, so `n P(Z n > 0) → 1`.
* Binary splitting, `½ δ₀ + ½ δ₂`: `σ² = 1` and `n P(Z n > 0) → 2`. The second moment about `0` is
  `2`, and would give the wrong limit `1`.
* One child each, `δ₁`: `σ² = 0` and `n P(Z n > 0) = n → ∞`.
* Infinite variance: the law `threeHalvesOffspring`, with generating function
  `s + (1 - s) ^ (3 / 2) / 2`, has mean one and `n P(Z n > 0) → 0`. More precisely,
  `n ^ 2 P(Z n > 0) → 16`, by
  `MeasureTheory.Measure.IsGaltonWatson.tendsto_rpow_mul_measureReal_pos`. For `n = 10 ^ 5` this
  predicts `n P(Z n > 0) ≈ 1.6 * 10 ^ (-4)`.
* More generally, for `1 < α < 2` the law with generating function `s + (1 - s) ^ α / α` has
  infinite variance, and `n ^ (1 / (α - 1)) P(Z n > 0) → ((α - 1) / α) ^ (-1 / (α - 1))`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 (i).
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Examples.GaltonWatsonKolmogorov

open GaltonWatsonConditionedTree (binary offspringMean_binary)
open GaltonWatsonLocalLimit (variance_binary)
open GaltonWatsonLocalLimitStable

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-! ### Finite variance -/

/-- With the geometric offspring law of masses `2 ^ (-(k + 1))`, the process survives to generation
`n` with probability `1 / (n + 1)`. -/
theorem measureReal_pos_geometricMeasure_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = 1 / (n + 1) := by
  have hiter (n : ℕ) : (pgf id (geometricMeasure unitInterval.half))^[n] 0 = n / (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hlt : |(1 - (unitInterval.half : ℝ)) * (n / (n + 1))| < 1 := by
        rw [unitInterval.coe_half, abs_of_nonneg (by norm_num; positivity), ← mul_div_assoc,
          div_lt_one hn]
        linarith
      rw [Function.iterate_succ_apply', ih, pgf_geometricMeasure unitInterval.half_ne_zero hlt,
        unitInterval.coe_half]
      have hden : 1 - (1 - 1 / 2 : ℝ) * (n / (n + 1)) = (n + 1 + 1) / (2 * (n + 1)) := by
        field_simp
        ring
      rw [hden]
      push_cast
      field_simp
  rw [h.measureReal_pos, hiter]
  field_simp
  ring

-- The same law has variance `2`, and Kolmogorov's estimate gives `n P(Z n > 0) → 2 / 2 = 1`.
example (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | 0 < Z n ω}) atTop (𝓝 1) := by
  have hlim := h.tendsto_mul_measureReal_pos (by norm_num [offspringMean_geometricMeasure])
    (geometricMeasure_singleton_ne_one unitInterval.half_ne_zero unitInterval.half_ne_one 1)
  rw [variance_natCast_geometricMeasure] at hlim
  norm_num at hlim
  simpa using hlim

-- For binary splitting `½ δ₀ + ½ δ₂`, of variance `1`, `n P(Z n > 0) → 2`.
example (h : IsGaltonWatson binary Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | 0 < Z n ω}) atTop (𝓝 2) := by
  simpa [variance_binary] using h.tendsto_mul_measureReal_pos offspringMean_binary (by simp)

-- When every individual has one child, `n P(Z n > 0) → 2 / 0 = ∞`.
example (h : IsGaltonWatson (dirac 1) Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * μ {ω | 0 < Z n ω}) atTop (𝓝 ∞) := by
  have hmean : (dirac 1 : Measure ℕ).offspringMean = 1 := by simp
  have hvar := (evariance_eq_zero_iff_of_offspringMean_eq_one hmean).2 (by simp)
  simpa [hvar, ENNReal.div_zero] using h.tendsto_mul_measure_pos hmean

/-! ### Infinite variance -/

/-- The generating function `s + (1 - s) ^ α / α` of `stableOffspring α` has the expansion of
`MeasureTheory.Measure.IsGaltonWatson.tendsto_rpow_mul_measureReal_pos` with `c = 1 / α`. -/
theorem tendsto_pgf_stableOffspring_sub_div_rpow {α : ℝ} (hα : α ∈ Ioc 1 2) :
    Tendsto (fun s ↦ (pgf id (stableOffspring α) s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 (1 / α)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
  have := (Real.rpow_pos_of_pos (sub_pos.2 hs.2) α).ne'
  rw [pgf_stableOffspring hα (abs_le.2 ⟨hs.1.le, hs.2.le⟩)]
  field_simp
  ring

/-- For `1 < α < 2` the offspring law with generating function `s + (1 - s) ^ α / α` has infinite
variance. -/
theorem evariance_stableOffspring {α : ℝ} (hα : α ∈ Ioo 1 2) :
    evariance (fun k : ℕ ↦ (k : ℝ)) (stableOffspring α) = ∞ := by
  have := isProbabilityMeasure_stableOffspring ⟨hα.1, hα.2.le⟩
  exact evariance_eq_top_of_tendsto_pgf_sub_div_rpow hα (one_div_pos.2 (zero_lt_one.trans hα.1)).ne'
    (tendsto_pgf_stableOffspring_sub_div_rpow ⟨hα.1, hα.2.le⟩)

-- For `1 < α ≤ 2` the process with generating function `s + (1 - s) ^ α / α` survives to generation
-- `n` with probability of order `n ^ (-1 / (α - 1))`.
example {α : ℝ} (hα : α ∈ Ioc 1 2) [IsProbabilityMeasure (stableOffspring α)]
    (h : IsGaltonWatson (stableOffspring α) Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)⁻¹ * μ.real {ω | 0 < Z n ω}) atTop
      (𝓝 (((α - 1) / α) ^ (-(α - 1)⁻¹))) := by
  simpa only [mul_one_div] using h.tendsto_rpow_mul_measureReal_pos hα.1
    (one_div_pos.2 (zero_lt_one.trans hα.1)).ne' (tendsto_pgf_stableOffspring_sub_div_rpow hα)

/-- The offspring law with generating function `s + (1 - s) ^ (3 / 2) / 2`. It is the mixture of the
point mass at `1`, of weight `1 / 4`, and of the law with generating function
`s + (1 - s) ^ (3 / 2) / (3 / 2)`, of weight `3 / 4`. -/
noncomputable def threeHalvesOffspring : Measure ℕ :=
  (1 / 4 : ℝ≥0∞) • dirac 1 + (3 / 4 : ℝ≥0∞) • stableOffspring (3 / 2)

/-- The defining formula of `threeHalvesOffspring`. -/
theorem threeHalvesOffspring_def : threeHalvesOffspring =
    (1 / 4 : ℝ≥0∞) • dirac 1 + (3 / 4 : ℝ≥0∞) • stableOffspring (3 / 2) := by
  rw [threeHalvesOffspring]

private theorem three_halves_mem : (3 / 2 : ℝ) ∈ Ioo 1 2 := by norm_num

instance : IsProbabilityMeasure threeHalvesOffspring := by
  have := isProbabilityMeasure_stableOffspring (Ioo_subset_Ioc_self three_halves_mem)
  have hw : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 + 3 : ℝ≥0∞) = 4 by norm_num,
      ENNReal.div_self (by simp) (by simp)]
  rw [threeHalvesOffspring_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hw _ _

/-- An individual has no child with probability `1 / 2`. -/
theorem threeHalvesOffspring_singleton_zero : threeHalvesOffspring {0} = 1 / 2 := by
  have h : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [threeHalvesOffspring_def, add_apply, smul_apply, smul_apply,
    stableOffspring_singleton, stableMass_zero, h, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- An individual has one child with probability `1 / 4`. -/
theorem threeHalvesOffspring_singleton_one : threeHalvesOffspring {1} = 1 / 4 := by
  simp [threeHalvesOffspring_def, stableOffspring_singleton, stableMass_one]

/-- On `[-1, 1]`, the generating function of `threeHalvesOffspring` is
`s + (1 - s) ^ (3 / 2) / 2`. -/
theorem pgf_threeHalvesOffspring {s : ℝ} (hs : |s| ≤ 1) :
    pgf id threeHalvesOffspring s = s + (1 - s) ^ (3 / 2 : ℝ) / 2 := by
  have hα := Ioo_subset_Ioc_self three_halves_mem
  have := isProbabilityMeasure_stableOffspring hα
  have hint {ν : Measure ℕ} [IsProbabilityMeasure ν] : Integrable (fun k : ℕ ↦ s ^ id k) ν :=
    integrable_pow_of_abs_le_one aemeasurable_id hs
  have h := pgf_stableOffspring hα hs
  rw [pgf_def] at h
  rw [pgf_def, threeHalvesOffspring_def, integral_add_measure (hint.smul_measure (by simp))
    (hint.smul_measure (by finiteness)), integral_smul_measure, integral_smul_measure, h,
    integral_dirac]
  norm_num
  ring

/-- The generating function of `threeHalvesOffspring` has the expansion of
`MeasureTheory.Measure.IsGaltonWatson.tendsto_rpow_mul_measureReal_pos` with `α = 3 / 2` and
`c = 1 / 2`. -/
theorem tendsto_pgf_threeHalvesOffspring_sub_div_rpow :
    Tendsto (fun s ↦ (pgf id threeHalvesOffspring s - s) / (1 - s) ^ (3 / 2 : ℝ)) (𝓝[<] 1)
      (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
  have := (Real.rpow_pos_of_pos (sub_pos.2 hs.2) (3 / 2)).ne'
  rw [pgf_threeHalvesOffspring (abs_le.2 ⟨hs.1.le, hs.2.le⟩), add_sub_cancel_left]
  field_simp

/-- The mean of `threeHalvesOffspring` is one. -/
theorem offspringMean_threeHalvesOffspring : threeHalvesOffspring.offspringMean = 1 :=
  offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow three_halves_mem.1
    tendsto_pgf_threeHalvesOffspring_sub_div_rpow

/-- The variance of `threeHalvesOffspring` is infinite. -/
theorem evariance_threeHalvesOffspring :
    eVar[(fun k : ℕ ↦ (k : ℝ)); threeHalvesOffspring] = ∞ :=
  evariance_eq_top_of_tendsto_pgf_sub_div_rpow three_halves_mem (by norm_num)
    tendsto_pgf_threeHalvesOffspring_sub_div_rpow

-- By Kolmogorov's estimate, `n P(Z n > 0) → 2 / ∞ = 0`.
example (h : IsGaltonWatson threeHalvesOffspring Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * μ {ω | 0 < Z n ω}) atTop (𝓝 0) := by
  simpa [evariance_threeHalvesOffspring] using
    h.tendsto_mul_measure_pos offspringMean_threeHalvesOffspring

/-- For the offspring law with generating function `s + (1 - s) ^ (3 / 2) / 2`,
`n ^ 2 P(Z n > 0) → 16`. -/
theorem tendsto_sq_mul_measureReal_pos_threeHalvesOffspring
    (h : IsGaltonWatson threeHalvesOffspring Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * μ.real {ω | 0 < Z n ω}) atTop (𝓝 16) := by
  have hlim := h.tendsto_rpow_mul_measureReal_pos three_halves_mem.1 (by norm_num)
    tendsto_pgf_threeHalvesOffspring_sub_div_rpow
  have hexp : ((3 / 2 : ℝ) - 1)⁻¹ = 2 := by norm_num
  have h16 : ((3 / 2 - 1) * (1 / 2) : ℝ) ^ (-2 : ℝ) = 16 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  simpa only [hexp, h16, Real.rpow_two] using hlim

end TauCeti.Examples.GaltonWatsonKolmogorov
