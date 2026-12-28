/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Probability.GaltonWatson.Survival.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.GeneratingFunction.Complex

/-!
# Yaglom's limit law for critical Galton–Watson processes

Let `Z` be a Galton–Watson process whose offspring law `ν` has mean one and finite variance
`σ² > 0`. By Kolmogorov's estimate it survives to generation `n` with probability about
`2 / (σ² n)`. **Yaglom's limit law** describes the size of the surviving generation: given
`Z n > 0`, the law of `Z n / n` converges weakly to the exponential law of mean `σ² / 2`.

The proof computes characteristic functions. Write `f w = ∫ k, w ^ k ∂ν` for the generating
function of `ν` on the closed complex unit disc. The characteristic function at `t` of `Z n / n`
given `Z n > 0` is `(f^[n] w - f^[n] 0) / (1 - f^[n] 0)` at `w = exp (i t / n)`. The reciprocal
defect `(1 - f z)⁻¹ - (1 - z)⁻¹` tends to `σ² / 2` as `z → 1` in the disc, and `f` does not
increase the distance to `1`, so the defects along the orbit of `w` are uniformly close to
`σ² / 2`. Telescoping them gives `(n (1 - f^[n] w))⁻¹ → i / t + σ² / 2`, and with Kolmogorov's
estimate the characteristic functions converge to that of the exponential law of rate `2 / σ²`.

## Main results

* `TauCeti.Probability.tendsto_inv_one_sub_iterate_integral_pow_sub_inv_one_sub_div`: for a
  mean-one offspring law of finite variance and points `w n ≠ 1` of the closed unit disc tending
  to `1`, `((1 - f^[n] (w n))⁻¹ - (1 - w n)⁻¹) / n → σ² / 2`.
* `MeasureTheory.Measure.IsGaltonWatson.tendsto_charFun_cond_pos`: the characteristic functions
  of `Z n / n` given `Z n > 0` converge to that of the exponential law of rate `2 / σ²`.
* `MeasureTheory.Measure.IsGaltonWatson.yaglom`: Yaglom's limit law.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 (ii). They prove it with trees, not with characteristic functions.
* H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966), 513–540.
* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*,
  Dokl. Akad. Nauk SSSR 56 (1947), 795–798.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-! ### The iterated generating function near one -/

/-- Let `f w = ∫ k, w ^ k ∂ν` be the generating function of an offspring law of mean one and
finite variance `σ²`. If the points `w n ≠ 1` of the closed unit disc of `𝕜 = ℝ` or `ℂ` tend to
`1`, then `((1 - f^[n] (w n))⁻¹ - (1 - w n)⁻¹) / n → σ² / 2`. -/
theorem tendsto_inv_one_sub_iterate_integral_pow_sub_inv_one_sub_div (hmean : ν.offspringMean = 1)
    (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ ∞) {w : ℕ → 𝕜}
    (hw : Tendsto w atTop (𝓝[Metric.closedBall 0 1 \ {1}] 1)) :
    Tendsto (fun n : ℕ ↦
        ((1 - (fun z : 𝕜 ↦ ∫ k, z ^ k ∂ν)^[n] (w n))⁻¹ - (1 - w n)⁻¹) / n) atTop
      (𝓝 ((Var[(fun k : ℕ ↦ (k : ℝ)); ν] : 𝕜) / 2)) := by
  set f : 𝕜 → 𝕜 := fun z ↦ ∫ k, z ^ k ∂ν
  set a : 𝕜 := (Var[(fun k : ℕ ↦ (k : ℝ)); ν] : 𝕜) / 2
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  -- Near `1` in the punctured disc the reciprocal defect of `f` is within `ε / 2` of `a`.
  obtain ⟨δ, hδ, hδa⟩ := Metric.mem_nhdsWithin_iff.mp <| Metric.tendsto_nhds.mp
    (tendsto_inv_one_sub_integral_pow_sub_inv_one_sub_of_offspringMean_eq_one
      (𝕜 := 𝕜) hmean hvar) (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', hne⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivWithinAt_integral_pow_one_of_offspringMean_eq_one hmean).eventually_ne
      (c := (1 : 𝕜)) one_ne_zero)
  -- That punctured neighbourhood is stable under `f`, so it contains the whole orbit of `w n`.
  set N : Set 𝕜 := Metric.ball 1 (min δ δ') ∩ (Metric.closedBall 0 1 \ {1})
  have hmaps : Set.MapsTo f N N := by
    rintro z ⟨hz, hzS⟩
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzS.1
    refine ⟨?_, mem_closedBall_zero_iff.mpr (norm_integral_pow_le_one (fun k ↦ k) hz1),
      hne ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hzS⟩⟩
    have hle := MeasureTheory.Measure.eNorm_one_sub_integral_pow_le ν hz1
    rw [← Measure.offspringMean_def, hmean, one_mul, eNorm_le_iff_norm_le] at hle
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz ⊢
    exact hle.trans_lt hz
  have hwN : ∀ᶠ n in atTop, w n ∈ N := hw <| inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 1 (lt_min hδ hδ'))) self_mem_nhdsWithin
  filter_upwards [hwN, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  -- Telescope along the orbit and average the `n` defects.
  have htel : (1 - f^[n] (w n))⁻¹ - (1 - w n)⁻¹ - n * a =
      ∑ k ∈ Finset.range n, ((1 - f (f^[k] (w n)))⁻¹ - (1 - f^[k] (w n))⁻¹ - a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [← Function.iterate_succ_apply' f]
    rw [Finset.sum_range_sub fun k ↦ (1 - f^[k] (w n))⁻¹, Function.iterate_zero_apply]
  have hbound : ‖(1 - f^[n] (w n))⁻¹ - (1 - w n)⁻¹ - n * a‖ ≤ n * (ε / 2) := by
    rw [htel]
    refine (norm_sum_le_of_le (f := fun k ↦ _) (n := fun _ ↦ ε / 2) _ fun k _ ↦ ?_).trans_eq
      (by simp)
    have hk := hmaps.iterate k hn
    rw [← dist_eq_norm]
    exact (hδa ⟨Metric.ball_subset_ball (min_le_left _ _) hk.1, hk.2⟩).le
  rw [dist_eq_norm, div_sub' hn0', norm_div, RCLike.norm_natCast,
    div_lt_iff₀ (Nat.cast_pos.mpr hn0)]
  nlinarith [(Nat.cast_pos (α := ℝ)).mpr hn0]

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For a mean-one offspring law of finite variance `σ² > 0`, with generating function
`f w = ∫ k, w ^ k ∂ν` on the complex unit disc and `r = 2 / σ²`,
`n (1 - f^[n] (exp (i t / n))) → -i t r / (r - i t)` for every real `t`. -/
private theorem tendsto_natCast_mul_one_sub_iterate_integral_pow_exp
    (hmean : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {r : ℝ} (hr : 0 < r)
    (hrσ : r = 2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν]) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (1 - (fun z : ℂ ↦ ∫ k, z ^ k ∂ν)^[n]
        (Complex.exp ((t / n : ℝ) * Complex.I)))) atTop
      (𝓝 (-(t * Complex.I) * r / (r - Complex.I * t))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Function.iterate_fixed (f := fun z : ℂ ↦ ∫ k, z ^ k ∂ν) (x := 1) (by simp)]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have htI : -((t : ℂ) * Complex.I) ≠ 0 := by simpa using ht
  have hrt : (r : ℂ) - Complex.I * t ≠ 0 := fun h0 ↦ hr.ne' (by simpa using congrArg Complex.re h0)
  have hw : Tendsto (fun n : ℕ ↦ (n : ℂ) * (1 - Complex.exp ((t / n : ℝ) * Complex.I))) atTop
      (𝓝 (-(t * Complex.I))) := by
    refine ((TauCeti.tendsto_inv_smul_exp_mul_ofReal_sub_one (t * Complex.I)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat,
        (eventually_ne_atTop 0).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.mpr hn)⟩)).neg.congr
      fun n ↦ ?_
    have harg : (t * Complex.I : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) = ((t / n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [Function.comp_apply, inv_inv, Complex.real_smul, harg, Complex.ofReal_natCast]
    ring
  have hw1 : Tendsto (fun n : ℕ ↦ Complex.exp ((t / n : ℝ) * Complex.I)) atTop
      (𝓝[Metric.closedBall 0 1 \ {1}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun x : ℝ ↦ Complex.exp (x * Complex.I) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
    · filter_upwards [hw.eventually_ne htI] with n hn
      exact ⟨mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I _).le,
        fun h ↦ hn (by rw [Set.mem_singleton_iff.mp h, sub_self, mul_zero])⟩
  have hsum := ((tendsto_inv_one_sub_iterate_integral_pow_sub_inv_one_sub_div hmean
    (evariance_ne_top hν)
    hw1).add (hw.inv₀ htI))
  -- The reciprocals tend to `σ² / 2 + i / t`, the reciprocal of the claimed limit.
  have hlim : ((Var[(fun k : ℕ ↦ (k : ℝ)); ν] : ℝ) : ℂ) / 2 + (-(t * Complex.I))⁻¹ =
      (-(t * Complex.I) * r / (r - Complex.I * t))⁻¹ := by
    have hσ : ((Var[(fun k : ℕ ↦ (k : ℝ)); ν] : ℝ) : ℂ) / 2 = (r : ℂ)⁻¹ := by
      rw [hrσ]
      push_cast
      rw [inv_div]
    rw [hσ, inv_add_inv hr' htI, inv_div]
    field_simp
    ring
  rw [RCLike.ofReal_eq_complex_ofReal, hlim] at hsum
  refine (tendsto_inv_iff₀ (div_ne_zero (mul_ne_zero htI hr') hrt)).mp (hsum.congr fun n ↦ ?_)
  rw [mul_inv, mul_inv]
  ring

/-! ### The size of a surviving generation -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

private theorem IsGaltonWatson.aemeasurable_div_cond_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    AEMeasurable (fun ω ↦ (Z n ω : ℝ) / n) (μ[|{ω | 0 < Z n ω}]) :=
  (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    (h.hasLaw n).aemeasurable).div_const _).mono_ac cond_absolutelyContinuous

/-- For a critical Galton–Watson process whose offspring law has finite variance `σ² > 0`, the
characteristic functions of `Z n / n` given `Z n > 0` converge pointwise to that of the
exponential law of rate `2 / σ²`. -/
theorem IsGaltonWatson.tendsto_charFun_cond_pos (h : IsGaltonWatson ν Z μ)
    (hmean : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h1 : ν {1} ≠ 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun ((μ[|{ω | 0 < Z n ω}]).map fun ω ↦ (Z n ω : ℝ) / n) t) atTop
      (𝓝 (charFun (expMeasure (2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν])) t)) := by
  have := h.isProbabilityMeasure
  have (n : ℕ) : IsProbabilityMeasure (μ[|{ω | 0 < Z n ω}]) :=
    h.isProbabilityMeasure_cond_pos (hmean.trans_ne one_ne_zero) n
  have hX := h.aemeasurable_div_cond_pos
  have hr : 0 < 2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν] :=
    div_pos two_pos (variance_pos_of_offspringMean_eq_one hmean hν h1)
  generalize hrσ : 2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν] = r at hr ⊢
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrt : (r : ℂ) - Complex.I * t ≠ 0 := fun h0 ↦ hr.ne' (by simpa using congrArg Complex.re h0)
  -- Kolmogorov's estimate, read in `ℂ`.
  have hden : Tendsto (fun n : ℕ ↦ (n : ℂ) * (μ.real {ω | 0 < Z n ω} : ℂ)) atTop (𝓝 r) := by
    simpa [hrσ, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (h.tendsto_mul_measureReal_pos hmean h1)
  have hlim := tendsto_const_nhds (x := (1 : ℂ)).sub
    ((tendsto_natCast_mul_one_sub_iterate_integral_pow_exp hmean hν hr hrσ.symm t).div hden hr')
  have hval : (1 : ℂ) - -(t * Complex.I) * r / (r - Complex.I * t) / r =
      charFun (expMeasure r) t := by
    rw [charFun_expMeasure hr, mul_div_right_comm, mul_div_cancel_right₀ _ hr', one_sub_div hrt]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hpos : (μ.real {ω | 0 < Z n ω} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (h.measureReal_pos_pos (hmean.trans_ne one_ne_zero) n).ne'
  have hint (ω : Ω) : Complex.exp (t * ((Z n ω / n : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t / n : ℝ) * Complex.I) ^ Z n ω := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  rw [charFun_apply_real, integral_map (hX n) (by fun_prop)]
  simp only [hint]
  have hS : (μ.real {ω | 0 < Z n ω} : ℂ) =
      1 - (fun z : ℂ ↦ ∫ k, z ^ k ∂ν)^[n] 0 :=
    h.ofReal_measureReal_pos (𝕜 := ℂ) n
  have hF0 : (fun z : ℂ ↦ ∫ k, z ^ k ∂ν)^[n] 0 =
      1 - (μ.real {ω | 0 < Z n ω} : ℂ) := by
    linear_combination hS
  rw [h.integral_pow_cond_pos n (Complex.norm_exp_ofReal_mul_I _).le,
    ← h.ofReal_measureReal_pos (𝕜 := ℂ) n, RCLike.ofReal_eq_complex_ofReal, hF0, Pi.div_apply]
  field_simp
  ring

/-- **Yaglom's limit law.** For a critical Galton–Watson process whose offspring law has finite
variance `σ² > 0`, the law of `Z n / n` given `Z n > 0` converges weakly to the exponential law of
mean `σ² / 2`, that is, of rate `2 / σ²`. The hypothesis `ν {1} ≠ 1` says that `σ² ≠ 0`; for the
point mass at one, `Z n / n = 1 / n → 0`. -/
theorem IsGaltonWatson.yaglom (h : IsGaltonWatson ν Z μ) (hmean : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h1 : ν {1} ≠ 1) (g : ℝ →ᵇ 𝕜) :
    Tendsto (fun n : ℕ ↦ ∫ ω, g ((Z n ω : ℝ) / n) ∂μ[|{ω | 0 < Z n ω}]) atTop
      (𝓝 (∫ x, g x ∂expMeasure (2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν]))) := by
  have := h.isProbabilityMeasure
  have (n : ℕ) : IsProbabilityMeasure (μ[|{ω | 0 < Z n ω}]) :=
    h.isProbabilityMeasure_cond_pos (hmean.trans_ne one_ne_zero) n
  have := isProbabilityMeasure_expMeasure
    (div_pos two_pos (variance_pos_of_offspringMean_eq_one hmean hν h1))
  have hX := h.aemeasurable_div_cond_pos
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto 𝕜 hX aemeasurable_id).mp
    (TendstoInDistribution.of_tendsto_charFun hX aemeasurable_id fun t ↦ ?_) g
  simpa only [Measure.map_id] using h.tendsto_charFun_cond_pos hmean hν h1 t

end Process

end MeasureTheory.Measure
