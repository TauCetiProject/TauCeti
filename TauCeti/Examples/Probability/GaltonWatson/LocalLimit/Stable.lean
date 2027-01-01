/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.LocalLimit.Stable
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose.Basic
import TauCeti.Probability.GaltonWatson.CriticalPGF
import TauCeti.RingTheory.Binomial

/-!
# Examples: the size of a critical BGW tree with stable offspring

Worked cases of `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_isLittleO`, which gives the
limit `d p_c(0)` of `n ^ (1 + 1 / α) P(|T| = n)` along `n ≡ 1 (mod d)` when the generating function
of the offspring law is `w + c (1 - w) ^ α + o(|1 - w| ^ α)`.

* Offspring law `½ δ₀ + ½ δ₂`: the generating function is `w + (1 - w) ^ 2 / 2`, so `α = 2`,
  `c = 1 / 2` and `d = 2`. The limit is `2 / √(2π)`, the one given by the finite variance theorem
  `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount`.
* For `1 < α < 2`, the offspring law with generating function `w + (1 - w) ^ α / α`: the span is
  `1` and the limit is `α ^ (1 / α) / (α Γ(1 - 1 / α))`. This law charges every `k ≥ 2` and has
  mean one and infinite variance.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimitStable

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary offspringSpan_binary)

/-- The generating function of `½ δ₀ + ½ δ₂` is `w + (1 - w) ^ 2 / 2`. -/
theorem integral_pow_binary (w : ℂ) :
    ∫ k, w ^ k ∂binary = w + (1 / 2 : ℝ) * (1 - w) ^ ((2 : ℝ) : ℂ) := by
  rw [integral_bernoulliMeasure]
  norm_num
  ring

/-- For the offspring law `½ δ₀ + ½ δ₂`, the stable theorem with `α = 2` and `c = 1 / 2` gives
`n ^ (3 / 2) P(|T| = n) → 2 / √(2π)` along the odd `n`. -/
example :
    Tendsto (fun j : ℕ ↦ ((2 * j + 1 : ℕ) : ℝ) ^ (1 + (2 : ℝ)⁻¹) *
      (bgwLaw binary).real {T : LocallyFiniteTree | T.vertexCount = (2 * j + 1 : ℕ)})
      atTop (𝓝 (2 / √(2 * Real.pi))) := by
  have h := tendsto_bgwLaw_vertexCount_of_isLittleO (ν := binary) (α := 2) (c := 1 / 2)
    one_lt_two (by norm_num) (by simp [integral_pow_binary])
  have hc : 2 * stableDensity 2 (1 / 2) 0 = 2 / √(2 * Real.pi) := by
    have h2 : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = √2 := by
      rw [neg_div, Real.rpow_neg_eq_inv_rpow, Real.sqrt_eq_rpow]
      norm_num
    rw [stableDensity_zero_right ⟨one_lt_two, le_rfl⟩, h2, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, Real.sqrt_mul zero_le_two]
    field_simp
    norm_num
  simpa only [offspringSpan_binary, Nat.cast_ofNat, hc] using h

/-! ### An offspring law in the domain of attraction of a stable law -/

variable {α : ℝ}

/-- The mass at `k` of the offspring law with generating function `w + (1 - w) ^ α / α`:
`1 / α` at `0`, `0` at `1`, and `(-α) (1 - α) ⋯ (k - 1 - α) / (α k!)` at `k ≥ 2`. -/
noncomputable def stableMass (α : ℝ) (k : ℕ) : ℝ :=
  Ring.multichoose (-α) k / α + if k = 1 then 1 else 0

/-- The offspring law with generating function `w + (1 - w) ^ α / α`, for `1 < α ≤ 2`. -/
noncomputable def stableOffspring (α : ℝ) : Measure ℕ :=
  .sum fun k ↦ ENNReal.ofReal (stableMass α k) • .dirac k

theorem stableMass_def (α : ℝ) (k : ℕ) :
    stableMass α k = Ring.multichoose (-α) k / α + if k = 1 then 1 else 0 := by
  rw [stableMass]

theorem stableMass_zero (α : ℝ) : stableMass α 0 = 1 / α := by
  simp [stableMass]

theorem stableMass_one (hα : α ≠ 0) : stableMass α 1 = 0 := by
  simp [stableMass, hα]

theorem stableMass_two (hα : α ≠ 0) : stableMass α 2 = (α - 1) / 2 := by
  have h := Ring.add_one_nsmul_multichoose_add_one (-α) 1
  simp only [stableMass, Nat.reduceAdd, Ring.multichoose_one_right, nsmul_eq_mul] at h ⊢
  field_simp
  push_cast at h
  simp
  linarith

/-- For `k ≥ 2`, `(k + 1) p (k + 1) = (k - α) p k`. -/
theorem add_one_mul_stableMass_add_one {k : ℕ} (hk : 2 ≤ k) :
    (k + 1) * stableMass α (k + 1) = (k - α) * stableMass α k := by
  have h := Ring.add_one_nsmul_multichoose_add_one (-α) k
  rw [nsmul_eq_mul, Nat.cast_add_one] at h
  rw [stableMass, stableMass, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero,
    ← mul_div_assoc, h]
  ring

theorem stableMass_nonneg (hα : α ∈ Set.Ioc 1 2) (k : ℕ) : 0 ≤ stableMass α k := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  match k with
  | 0 => rw [stableMass_zero]; positivity
  | 1 => rw [stableMass_one hα0.ne']
  | k + 2 =>
    induction k with
    | zero => rw [stableMass_two hα0.ne']; linarith [hα.1]
    | succ k ih =>
      have h := add_one_mul_stableMass_add_one (α := α) (Nat.le_add_left 2 k)
      have hk : (0 : ℝ) ≤ (k + 2 : ℕ) - α := by
        push_cast
        linarith [hα.2, Nat.cast_nonneg (α := ℝ) k]
      exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg hk ih) (by positivity)

/-- For `1 < α < 2` the offspring law with generating function `w + (1 - w) ^ α / α` charges every
`k ≥ 2`. -/
theorem stableMass_pos (hα : α ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) : 0 < stableMass α k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [stableMass_two (zero_lt_one.trans hα.1).ne']
    linarith [hα.1]
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h := mul_pos (show 0 < k - α by linarith [hα.2]) ih
    rw [← add_one_mul_stableMass_add_one hk] at h
    exact pos_of_mul_pos_right h (by positivity)

/-- The mass of `stableOffspring α` at `k`. -/
theorem stableOffspring_singleton (α : ℝ) (k : ℕ) :
    stableOffspring α {k} = ENNReal.ofReal (stableMass α k) :=
  Measure.sum_smul_dirac_singleton

/-- On the closed unit disc, the generating function of `stableOffspring α` is
`w + (1 - w) ^ α / α`. -/
theorem integral_pow_stableOffspring (hα : α ∈ Set.Ioc 1 2) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ k, w ^ k ∂stableOffspring α = w + (1 / α : ℝ) * (1 - w) ^ (α : ℂ) := by
  have h := ((hasSum_multichoose_neg_mul_pow_of_norm_le_one (α := α)
    (by simpa using zero_lt_one.trans hα.1) hw).mul_left ((1 / α : ℝ) : ℂ)).add (hasSum_ite_eq 1 w)
  rw [stableOffspring, integral_sum_dirac fun _ ↦ ENNReal.ofReal_ne_top, add_comm w, ← h.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hcast : ((Ring.multichoose (-α) k : ℝ) : ℂ) = Ring.multichoose (-α : ℂ) k := by
    simpa using Ring.map_multichoose Complex.ofRealHom (-α) k
  rw [ENNReal.toReal_ofReal (stableMass_nonneg hα k), Complex.real_smul, stableMass]
  push_cast
  rw [hcast]
  rcases eq_or_ne k 1 with rfl | hk
  · simp
    ring
  · simp [hk]
    ring

/-- For `1 < α ≤ 2`, the generating function of `stableOffspring α` is `s + (1 - s) ^ α / α` on
`[-1, 1]`. -/
theorem pgf_stableOffspring (hα : α ∈ Set.Ioc 1 2) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (stableOffspring α) s = s + (1 - s) ^ α / α := by
  have h := integral_pow_stableOffspring hα (w := s) (by simpa using hs)
  rw [← Complex.ofReal_inj, pgf_def, ← integral_complex_ofReal]
  simp only [id_eq, Complex.ofReal_pow, h, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_cpow (sub_nonneg.2 (abs_le.1 hs).2), Complex.ofReal_sub]
  ring

/-- The span of `stableOffspring α` is `1` for `1 < α < 2`, since it charges `2` and `3`. For
`α = 2` it is the law `½ δ₀ + ½ δ₂`, of span `2`. -/
theorem offspringSpan_stableOffspring (hα : α ∈ Set.Ioo 1 2) :
    (stableOffspring α).offspringSpan = 1 := by
  have hdvd {k : ℕ} (hk : 2 ≤ k) : (stableOffspring α).offspringSpan ∣ k :=
    offspringSpan_dvd (by simpa [stableOffspring_singleton] using stableMass_pos hα hk)
  simpa using Nat.dvd_sub (hdvd (Nat.le_succ 2)) (hdvd le_rfl)

/-- For `1 < α ≤ 2`, the generating function of `stableOffspring α` is
`w + (1 - w) ^ α / α + o(|1 - w| ^ α)` as `w → 1` on the unit circle. This is the hypothesis of
`MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_isLittleO`, with `c = 1 / α`. The error is in
fact `0`, by `integral_pow_stableOffspring`. -/
theorem isLittleO_integral_pow_stableOffspring (hα : α ∈ Set.Ioc 1 2) :
    (fun w : ℂ ↦ ∫ k, w ^ k ∂stableOffspring α - w - (1 / α : ℝ) * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α := by
  refine (isLittleO_zero _ _).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [integral_pow_stableOffspring hα (mem_sphere_zero_iff_norm.1 hw).le]
  ring

/-- For `1 < α ≤ 2`, `stableOffspring α` is a probability measure. -/
theorem isProbabilityMeasure_stableOffspring (hα : α ∈ Set.Ioc 1 2) :
    IsProbabilityMeasure (stableOffspring α) :=
  isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (zero_lt_one.trans hα.1).ne'
    (isLittleO_integral_pow_stableOffspring hα)

/-- For `1 < α ≤ 2`, the generating function of `stableOffspring α` is
`s + (1 - s) ^ α / α + o((1 - s) ^ α)` as `s ↑ 1`. This is the hypothesis of
`MeasureTheory.Measure.IsGaltonWatson.tendsto_rpow_mul_measureReal_pos`, with `c = 1 / α`. -/
theorem tendsto_pgf_stableOffspring_sub_div_rpow (hα : α ∈ Set.Ioc 1 2) :
    Tendsto (fun s ↦ (pgf id (stableOffspring α) s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 (1 / α)) :=
  tendsto_pgf_sub_div_rpow_of_pgf_eq fun _ ↦ pgf_stableOffspring hα

/-- For `1 < α ≤ 2`, `stableOffspring α` has mean one. -/
theorem offspringMean_stableOffspring (hα : α ∈ Set.Ioc 1 2) :
    (stableOffspring α).offspringMean = 1 := by
  have := isProbabilityMeasure_stableOffspring hα
  exact offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα.1
    (tendsto_pgf_stableOffspring_sub_div_rpow hα)

/-- For `1 < α < 2`, `stableOffspring α` has infinite variance. -/
theorem evariance_stableOffspring (hα : α ∈ Set.Ioo 1 2) :
    evariance (fun k : ℕ ↦ (k : ℝ)) (stableOffspring α) = ∞ := by
  have hα' := Set.Ioo_subset_Ioc_self hα
  have := isProbabilityMeasure_stableOffspring hα'
  exact evariance_eq_top_of_tendsto_pgf_sub_div_rpow hα (one_div_pos.2 (zero_lt_one.trans hα.1)).ne'
    (tendsto_pgf_stableOffspring_sub_div_rpow hα')

/-- For the offspring law with generating function `w + (1 - w) ^ α / α`, `1 < α < 2`,
`n ^ (1 + 1 / α) P(|T| = n) → α ^ (1 / α) / (α Γ(1 - 1 / α))`. -/
example (hα : α ∈ Set.Ioo 1 2) :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 + α⁻¹) *
      (bgwLaw (stableOffspring α)).real {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)})
      atTop (𝓝 (α ^ (1 / α) / (α * Real.Gamma (1 - 1 / α)))) := by
  have hα' : α ∈ Set.Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have h := tendsto_bgwLaw_vertexCount_of_isLittleO hα.1 (by positivity)
    (isLittleO_integral_pow_stableOffspring hα')
  have hc : (1 / α : ℝ) ^ (-1 / α) = α ^ (1 / α) := by
    rw [neg_div, Real.rpow_neg_eq_inv_rpow, one_div, inv_inv]
  simpa only [offspringSpan_stableOffspring hα, one_mul, Nat.cast_one,
    stableDensity_zero_right hα', hc] using h

end TauCeti.Examples.GaltonWatsonLocalLimitStable
