/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DensePoles
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Probability.Distributions.Uniform.Ball.LogarithmicPotential

/-!
# Multiples of the logarithmic kernel and the two alternatives of Hartogs' lemma

For `c ≥ 0` the function `s_c(y) = -(c log ‖y‖)` on the unit disc `D` of `ℂ`, with the value `⊤`
at the origin when `c > 0`, is superharmonic in the extended-real sense of
`TauCeti.IsSuperharmonicOn` (`TauCeti.isSuperharmonicOn_neg_mul_log_enorm`). Here `log ‖y‖` is
`ENNReal.log ‖y‖ₑ`, the extended-real logarithm, equal to `⊥` at `0`. On `D`, `s_c` is
`c log (2 / ‖y‖) - c log 2`, a multiple of `TauCeti.logPoleKernel 0` shifted by a constant.

The families `s_k` and `s_{1/(k+1)}`, `k ∈ ℕ`, show the two alternatives of the Hartogs dichotomy
for superharmonic functions bounded below
(`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`):

* the least value of `s_c` on `closedBall 0 ρ`, `ρ > 0`, is `-(c log ρ)`
  (`TauCeti.isLeast_image_neg_mul_log_enorm_closedBall`), so `s_k → ⊤` uniformly on each compact
  subset of `D` (`TauCeti.forall_eventually_lt_neg_mul_log_enorm`);
* `s_c ≥ 0` on `D` (`TauCeti.neg_mul_log_enorm_nonneg`) and `∫_D s_c = cπ/2`
  (`TauCeti.setLIntegral_ball_toENNReal_neg_mul_log_enorm`), so `s_{1/(k+1)} → 0` in `L¹(D)`
  (`TauCeti.tendsto_setLIntegral_ball_toENNReal_neg_mul_log_enorm`), while `s_{1/(k+1)}(0) = ⊤` for
  every `k` (`TauCeti.neg_mul_log_enorm_zero`).

In the sign convention of subharmonic functions these are `u_k = k log ‖y‖`, which tends to `-∞`
locally uniformly on `D`, and `u_k = log ‖y‖ / (k + 1)`, which tends to `0` in `L¹(D)` although
`u_k(0) = -∞`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal

namespace TauCeti

/-- Off the origin, the extended-real function `-(c log ‖y‖)` is the real number
`-(c * log ‖y‖)`. -/
private theorem neg_mul_log_enorm_of_ne {c : ℝ} {y : ℂ} (hy : y ≠ 0) :
    -((c : EReal) * ENNReal.log ‖y‖ₑ) = ((-(c * log ‖y‖) : ℝ) : EReal) := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hy), ← EReal.coe_mul,
    EReal.coe_neg]

/-- On the closed unit disc, `-(c log ‖y‖)` is `c log (2 / ‖y‖) - c log 2`, written with the
kernel `TauCeti.logPoleKernel 0`. -/
private theorem neg_mul_log_enorm_eq_mul_logPoleKernel_add {c : ℝ} (hc : 0 ≤ c) {y : ℂ}
    (hy : ‖y‖ ≤ 1) :
    -((c : EReal) * ENNReal.log ‖y‖ₑ) =
      ((ENNReal.ofReal c * logPoleKernel 0 y : ℝ≥0∞) : EReal) + ((-(c * log 2) : ℝ) : EReal) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases hc.eq_or_lt with rfl | hc
    · simp
    · simp only [eNorm_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hc, EReal.neg_bot,
        logPoleKernel_self, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', EReal.coe_ennreal_top]
      exact (EReal.top_add_coe _).symm
  have hlog : 0 ≤ log (2 / ‖y‖) := log_nonneg <| by
    rw [le_div_iff₀ (norm_pos_iff.2 hy0)]
    linarith
  -- The real identity `c log (2 / ‖y‖) - c log 2 = -(c log ‖y‖)`.
  have hreal : c * log (2 / ‖y‖) + -(c * log 2) = -(c * log ‖y‖) := by
    rw [log_div two_ne_zero (norm_ne_zero_iff.2 hy0)]
    ring
  rw [neg_mul_log_enorm_of_ne hy0, logPoleKernel_of_ne hy0, ← hreal]
  simp [← ENNReal.ofReal_mul hc, mul_nonneg hc hlog]

/-- **Multiples of the logarithmic kernel are superharmonic.** For `c ≥ 0`, the function
`y ↦ -(c log ‖y‖)`, equal to `⊤` at the origin when `c > 0`, is superharmonic on the unit disc
of `ℂ`. -/
theorem isSuperharmonicOn_neg_mul_log_enorm {c : ℝ} (hc : 0 ≤ c) :
    IsSuperharmonicOn (fun y : ℂ ↦ -((c : EReal) * ENNReal.log ‖y‖ₑ)) (ball 0 1) := by
  have h := isSuperharmonicOn_tsum_mul_logPoleKernel (a := fun _ : Unit ↦ ENNReal.ofReal c)
    (q := fun _ ↦ 0) (by simp) (by simp)
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
  exact (h.add_const _).congr fun y hy ↦
    (neg_mul_log_enorm_eq_mul_logPoleKernel_add hc (mem_ball_zero_iff.1 hy).le).symm

/-- For `c > 0` the function `-(c log ‖y‖)` has a pole at the origin. -/
theorem neg_mul_log_enorm_zero {c : ℝ} (hc : 0 < c) :
    -((c : EReal) * ENNReal.log ‖(0 : ℂ)‖ₑ) = ⊤ := by
  simp [EReal.coe_mul_bot_of_pos hc]

/-- **The infimum of `-(c log ‖y‖)` over a disc about the pole.** For `c ≥ 0` and `ρ > 0`, the
least value of `-(c log ‖y‖)` on `closedBall 0 ρ` is `-(c log ρ)`, attained on the circle of
radius `ρ`. -/
theorem isLeast_image_neg_mul_log_enorm_closedBall {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) :
    IsLeast ((fun y : ℂ ↦ -((c : EReal) * ENNReal.log ‖y‖ₑ)) '' closedBall 0 ρ)
      ((-(c * log ρ) : ℝ) : EReal) := by
  have hρ' : ENNReal.log (ENNReal.ofReal ρ) = (log ρ : EReal) := ENNReal.log_ofReal_of_pos hρ
  have hnorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨⟨(ρ : ℂ), mem_closedBall_zero_iff.2 hnorm.le, ?_⟩, ?_⟩
  · beta_reduce
    rw [← ofReal_norm, hnorm, hρ', ← EReal.coe_mul, EReal.coe_neg]
  · rintro _ ⟨y, hy, rfl⟩
    rw [EReal.coe_neg, EReal.coe_mul, ← hρ', EReal.neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 hc)
    rw [ENNReal.log_le_log_iff, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hy)

/-- `-(c log ‖y‖)` is nonnegative on the closed unit disc. -/
theorem neg_mul_log_enorm_nonneg {c : ℝ} (hc : 0 ≤ c) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    0 ≤ -((c : EReal) * ENNReal.log ‖y‖ₑ) := by
  simpa using (isLeast_image_neg_mul_log_enorm_closedBall hc one_pos).2
    ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩

/-- **The first alternative of Hartogs' lemma.** The superharmonic functions
`s_k(y) = -(k log ‖y‖)` tend to `⊤` uniformly on each compact subset of the unit disc. In the sign
of subharmonic functions, `k log ‖y‖ → -∞` locally uniformly on the disc. -/
theorem forall_eventually_lt_neg_mul_log_enorm :
    ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∀ M : ℝ,
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ K, (M : EReal) < -(((k : ℝ) : EReal) * ENNReal.log ‖y‖ₑ) := by
  intro K hK1 hK M
  obtain ⟨ρ, hρ1, hKρ⟩ := exists_lt_subset_ball hK.isClosed hK1
  -- Enlarge `ρ` so that `0 < ρ < 1`; then `-log ρ > 0`.
  set ρ' := max ρ (1 / 2)
  have hρ' : 0 < ρ' := lt_max_of_lt_right one_half_pos
  have hlog : 0 < -log ρ' := neg_pos.2 (log_neg hρ' (max_lt hρ1 one_half_lt_one))
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hlog).eventually_gt_atTop M]
    with k hk y hy
  have hle := (isLeast_image_neg_mul_log_enorm_closedBall (Nat.cast_nonneg k) hρ').2
    ⟨y, ball_subset_closedBall (ball_subset_ball (le_max_left _ _) (hKρ hy)), rfl⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hle
  linarith

/-- **The integral of `-(c log ‖y‖)` over the unit disc** is `cπ/2`. -/
theorem setLIntegral_ball_toENNReal_neg_mul_log_enorm {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ y in ball (0 : ℂ) 1, (-((c : EReal) * ENNReal.log ‖y‖ₑ)).toENNReal =
      ENNReal.ofReal (c * π / 2) := by
  have hint : IntegrableOn (fun y : ℂ ↦ -(c * log ‖y‖)) (ball 0 1) := by
    have h := integrableOn_ball_log_norm_sub (μ := volume) (0 : ℂ) 0 1
    simp only [zero_sub, norm_neg] at h
    exact (h.const_mul c).neg
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)] fun y ↦ -(c * log ‖y‖) := by
    refine (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hc
      (log_nonpos (norm_nonneg y) (mem_ball_zero_iff.1 hy).le))
  have hval : ∫ y in ball (0 : ℂ) 1, -(c * log ‖y‖) = c * π / 2 := by
    have h := Probability.setIntegral_ball_log_norm_sub_eq_logarithmicPotential (0 : ℂ) 0 1
    rw [Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt 0 (by simp)] at h
    simp only [zero_sub, norm_neg, norm_zero, log_one] at h
    rw [integral_neg, integral_const_mul, h]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))] with y hy
  rw [neg_mul_log_enorm_of_ne hy, EReal.real_coe_toENNReal]

/-- **The second alternative of Hartogs' lemma.** The superharmonic functions
`s_k(y) = -(log ‖y‖ / (k + 1))`, nonnegative on the unit disc, tend to `0` in `L¹` of the disc,
although `s_k(0) = ⊤` for every `k` (`TauCeti.neg_mul_log_enorm_zero`). -/
theorem tendsto_setLIntegral_ball_toENNReal_neg_mul_log_enorm :
    Tendsto (fun k : ℕ ↦ ∫⁻ y in ball (0 : ℂ) 1,
      (-(((1 / ((k : ℝ) + 1) : ℝ) : EReal) * ENNReal.log ‖y‖ₑ)).toENNReal) atTop (𝓝 0) := by
  have h (k : ℕ) := setLIntegral_ball_toENNReal_neg_mul_log_enorm
    (c := 1 / ((k : ℝ) + 1)) (by positivity)
  simp only [h]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (π / 2)).congr
    fun k ↦ by ring

end TauCeti
