/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Uniform.Ball.LogarithmicPotential

/-!
# Superharmonic functions with poles on a dense set

On the unit disc `D` of the plane `ℂ`, the function

`s(y) = ∑ₘ aₘ log (2 / ‖y - qₘ‖)`

with nonnegative weights of finite sum and poles `qₘ` in the closed disc is superharmonic, in the
extended-real sense of `TauCeti.IsSuperharmonicOn`, and integrable on `D` with
`∫_D s ≤ 2π ∑ₘ aₘ`. Every term is nonnegative on `D`, since `‖y - qₘ‖ < 2` there, and the value
of `s` at each pole `qₘ` with `aₘ ≠ 0` is `⊤`.

Choosing the poles dense in `D` and the weights `2^{-(m+1)}/(k+1)` gives a sequence of
nonnegative superharmonic functions `s_k` on `D` that tends to `0` in `L¹(D)` and yet equals `⊤`
on a dense subset of `D` for every `k`
(`TauCeti.exists_isSuperharmonicOn_tendsto_setLIntegral_zero_and_subset_closure_eq_top`). This is
the example showing that in Hartogs' lemma for a sequence of superharmonic functions bounded
below, `s(y) ≤ liminf s_k(y)` for the `L¹_loc` limit `s` (here `s = 0`) can be strict on a dense
set: convergence in `L¹_loc` does not give pointwise convergence. In the sign convention of
subharmonic functions it is the sequence `u_k = -s_k`, with `v = Σ 2^{-m} log (‖y - qₘ‖ / 2)`.

The kernel `log (2 / ‖y - q‖)` is `TauCeti.logPoleKernel q`, a continuous function with values in
`[0, ⊤]` and value `⊤` at its pole. Its super-mean-value inequality on discs
(`TauCeti.setLIntegral_ball_logPoleKernel_le`) is the sub-mean-value inequality of `log ‖q - ·‖`,
`TauCeti.Probability.log_norm_sub_le_logarithmicPotential_uniformBallMeasure`, and the integral
`∫_{B(q, 2)} log (2 / ‖y - q‖) dy = 2π` (`TauCeti.setLIntegral_ball_two_logPoleKernel`) comes from
the logarithmic potential of the uniform law on a disc.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
-/

public section

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal

namespace TauCeti

/-- The logarithmic kernel `y ↦ log (2 / ‖y - q‖)` of the plane with values in `[0, ⊤]`. It is
`⊤` at the pole `q` (`TauCeti.logPoleKernel_self`) and `ENNReal.ofReal (log (2 / ‖y - q‖))`
elsewhere (`TauCeti.logPoleKernel_of_ne`), so it is truncated at `0` only where `‖y - q‖ > 2`. -/
noncomputable def logPoleKernel (q y : ℂ) : ℝ≥0∞ :=
  (-ENNReal.log (‖y - q‖ₑ / 2)).toENNReal

@[simp]
theorem logPoleKernel_self (q : ℂ) : logPoleKernel q q = ⊤ := by
  simp [logPoleKernel]

/-- Off its pole the kernel is `log (2 / ‖y - q‖)`, truncated below at `0`. -/
theorem logPoleKernel_of_ne {q y : ℂ} (h : y ≠ q) :
    logPoleKernel q y = ENNReal.ofReal (log (2 / ‖y - q‖)) := by
  have hpos : 0 < ‖y - q‖ / 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 h)
    positivity
  have hlog : ENNReal.log (‖y - q‖ₑ / 2) = log (‖y - q‖ / 2) := by
    rw [← ENNReal.log_ofReal_of_pos hpos, ENNReal.ofReal_div_of_pos two_pos, ofReal_norm]
    simp
  simp [logPoleKernel, hlog, ← log_inv]

/-- The kernel is `⊤` exactly at its pole. -/
@[simp]
theorem logPoleKernel_eq_top_iff {q y : ℂ} : logPoleKernel q y = ⊤ ↔ y = q := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ logPoleKernel_self q⟩
  rw [logPoleKernel_of_ne hne] at h
  exact ENNReal.ofReal_ne_top h

theorem logPoleKernel_ne_top {q y : ℂ} (h : y ≠ q) : logPoleKernel q y ≠ ⊤ :=
  logPoleKernel_eq_top_iff.not.2 h

@[fun_prop]
theorem continuous_logPoleKernel (q : ℂ) : Continuous (logPoleKernel q) := by
  have hdiv : Continuous fun y : ℂ ↦ ‖y - q‖ₑ / 2 :=
    ENNReal.continuous_div_const 2 two_ne_zero |>.comp (by fun_prop)
  exact EReal.continuous_toENNReal.comp <| continuous_neg.comp <|
    ENNReal.logHomeomorph.continuous.comp hdiv

@[fun_prop]
theorem measurable_logPoleKernel (q : ℂ) : Measurable (logPoleKernel q) :=
  (continuous_logPoleKernel q).measurable

/-- The logarithmic kernel `log ‖q - ·‖` is integrable on every disc. -/
private theorem integrableOn_ball_log_norm_sub (q x : ℂ) (r : ℝ) :
    IntegrableOn (fun y ↦ log ‖q - y‖) (ball x r) :=
  (locallyIntegrable_log_norm_sub q).integrableOn_isCompact (isCompact_closedBall x r)
    |>.mono_set ball_subset_closedBall

/-- Off the pole and within distance `2` of it, the kernel is `log 2 - log ‖q - y‖`, written with
`‖q - y‖` to match the logarithmic potential. -/
private theorem logPoleKernel_eq_ofReal_log_two_sub {q y : ℂ} (h : y ≠ q) :
    logPoleKernel q y = ENNReal.ofReal (log 2 - log ‖q - y‖) := by
  rw [logPoleKernel_of_ne h, log_div two_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 h)),
    norm_sub_rev]

/-- On a disc in `closedBall q 2` the integral of the kernel is that of `log 2 - log ‖q - ·‖`,
which is integrable and nonnegative there. -/
private theorem setLIntegral_ball_logPoleKernel_eq {q x : ℂ} {r : ℝ}
    (hsub : ball x r ⊆ closedBall q 2) :
    ∫⁻ y in ball x r, logPoleKernel q y =
      ENNReal.ofReal (∫ y in ball x r, (log 2 - log ‖q - y‖)) := by
  have hint : IntegrableOn (fun y ↦ log 2 - log ‖q - y‖) (ball x r) :=
    (integrableOn_const measure_ball_lt_top.ne).sub (integrableOn_ball_log_norm_sub q x r)
  have hnn : 0 ≤ᵐ[volume.restrict (ball x r)] fun y ↦ log 2 - log ‖q - y‖ := by
    refine (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_
    have h2 : ‖q - y‖ ≤ 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hsub hy
    rcases (norm_nonneg (q - y)).eq_or_lt with h0 | h0
    · simp only [Pi.zero_apply, ← h0, log_zero, sub_zero]
      exact log_nonneg one_le_two
    · exact sub_nonneg.2 (log_le_log h0 h2)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton q))] with y hy
  exact logPoleKernel_eq_ofReal_log_two_sub hy

/-- The integral of `log 2 - log ‖q - ·‖` over a disc, in terms of the logarithmic potential of the
uniform law on the disc. -/
private theorem setIntegral_ball_log_two_sub_eq (q x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in ball x r, (log 2 - log ‖q - y‖) =
      π * r ^ 2 * (log 2 - (Probability.uniformBallMeasure x r).logarithmicPotential q) := by
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne)
    (integrableOn_ball_log_norm_sub q x r), setIntegral_const, smul_eq_mul,
    Complex.volume_real_ball x hr,
    Probability.setIntegral_ball_log_norm_sub_eq_logarithmicPotential, mul_sub]

/-- **The super-mean-value inequality for the logarithmic kernel.** On every disc contained in
`closedBall q 2`, the integral of `log (2 / ‖· - q‖)` is at most the area times its value at the
centre. -/
theorem setLIntegral_ball_logPoleKernel_le {q x : ℂ} {r : ℝ} (hsub : ball x r ⊆ closedBall q 2) :
    ∫⁻ y in ball x r, logPoleKernel q y ≤ volume (ball x r) * logPoleKernel q x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne x q with rfl | hxq
  · rw [logPoleKernel_self, ENNReal.mul_top (measure_ball_pos volume x hr).ne']
    exact le_top
  rw [setLIntegral_ball_logPoleKernel_eq hsub, logPoleKernel_eq_ofReal_log_two_sub hxq,
    ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [setIntegral_ball_log_two_sub_eq q x hr.le, ← measureReal_def,
    Complex.volume_real_ball x hr.le]
  gcongr
  exact Probability.log_norm_sub_le_logarithmicPotential_uniformBallMeasure x hr.le hxq.symm

/-- The integral of `log (2 / ‖y - q‖)` over the disc `B(q, 2)` is `2π`. -/
theorem setLIntegral_ball_two_logPoleKernel (q : ℂ) :
    ∫⁻ y in ball q 2, logPoleKernel q y = ENNReal.ofReal (2 * π) := by
  rw [setLIntegral_ball_logPoleKernel_eq ball_subset_closedBall,
    setIntegral_ball_log_two_sub_eq q q zero_le_two,
    Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt q (by simp)]
  congr 1
  rw [sub_self, norm_zero]
  ring

section Series

variable {ι : Type*} [Countable ι] {a : ι → ℝ≥0∞} {q : ι → ℂ}

/-- The unit disc lies in the disc of radius `2` about every point of the closed unit disc. -/
private theorem ball_zero_one_subset_ball_two {p : ℂ} (hp : ‖p‖ ≤ 1) :
    ball (0 : ℂ) 1 ⊆ ball p 2 := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm]
  linarith [norm_sub_le y p]

/-- The series of kernels integrates termwise. -/
private theorem lintegral_tsum_mul_logPoleKernel (s : Set ℂ) :
    ∫⁻ y in s, ∑' i, a i * logPoleKernel (q i) y =
      ∑' i, a i * ∫⁻ y in s, logPoleKernel (q i) y := by
  rw [lintegral_tsum fun i ↦ ((measurable_logPoleKernel (q i)).const_mul (a i)).aemeasurable]
  exact tsum_congr fun i ↦ lintegral_const_mul _ (measurable_logPoleKernel (q i))

/-- **The integral of a series of logarithmic kernels on the unit disc.** For poles in the closed
unit disc, `∫_D ∑ aᵢ log (2 / ‖y - qᵢ‖) dy ≤ 2π ∑ aᵢ`. -/
theorem setLIntegral_ball_tsum_logPoleKernel_le (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∫⁻ y in ball (0 : ℂ) 1, ∑' i, a i * logPoleKernel (q i) y ≤
      ENNReal.ofReal (2 * π) * ∑' i, a i := by
  rw [lintegral_tsum_mul_logPoleKernel, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [mul_comm, ← setLIntegral_ball_two_logPoleKernel (q i)]
  gcongr
  exact ball_zero_one_subset_ball_two (hq i)

omit [Countable ι] in
/-- A series of logarithmic kernels is `⊤` at every pole carrying a nonzero weight. -/
theorem tsum_mul_logPoleKernel_eq_top {i : ι} (hi : a i ≠ 0) :
    ∑' j, a j * logPoleKernel (q j) (q i) = ⊤ :=
  tsum_eq_top_of_eq_top ⟨i, by rw [logPoleKernel_self, ENNReal.mul_top hi]⟩

omit [Countable ι] in
/-- With weights of finite sum, a series of logarithmic kernels is lower semicontinuous. -/
private theorem lowerSemicontinuous_tsum_mul_logPoleKernel (ha : ∑' i, a i ≠ ⊤) :
    LowerSemicontinuous fun y ↦ ∑' i, a i * logPoleKernel (q i) y :=
  lowerSemicontinuous_tsum fun i ↦ ((ENNReal.continuous_const_mul
    (ne_top_of_tsum_ne_top ha i)).comp (continuous_logPoleKernel (q i))).lowerSemicontinuous

/-- **A series of logarithmic kernels is superharmonic.** For nonnegative weights `aᵢ` of finite
sum and poles `qᵢ` in the closed unit disc, `y ↦ ∑ aᵢ log (2 / ‖y - qᵢ‖)` is superharmonic on the
unit disc of `ℂ`. -/
theorem isSuperharmonicOn_tsum_mul_logPoleKernel (ha : ∑' i, a i ≠ ⊤) (hq : ∀ i, ‖q i‖ ≤ 1) :
    IsSuperharmonicOn (fun y ↦ ((∑' i, a i * logPoleKernel (q i) y : ℝ≥0∞) : EReal))
      (ball 0 1) where
  lowerSemicontinuousOn := by
    refine LowerSemicontinuous.lowerSemicontinuousOn ?_ _
    exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_tsum_mul_logPoleKernel ha)
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  ne_bot _ _ := EReal.coe_ennreal_ne_bot _
  ballMean_le x r _ hsub := by
    refine (ballMean_coe_ennreal_le_setLAverage _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul' ?_
    rw [lintegral_tsum_mul_logPoleKernel, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [mul_left_comm]
    gcongr
    exact setLIntegral_ball_logPoleKernel_le <| ball_subset_closedBall.trans <| hsub.trans <|
      (ball_zero_one_subset_ball_two (hq i)).trans ball_subset_closedBall
  exists_ne_top x hx := by
    rw [(convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hx]
    have hfin : ∫⁻ y in ball (0 : ℂ) 1, ∑' i, a i * logPoleKernel (q i) y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
        (setLIntegral_ball_tsum_logPoleKernel_le hq)
    have hmeas : Measurable fun y ↦ ∑' i, a i * logPoleKernel (q i) y :=
      (lowerSemicontinuous_tsum_mul_logPoleKernel ha).measurable
    have : (ae (volume.restrict (ball (0 : ℂ) 1))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume 0 one_pos).ne'
    obtain ⟨y, hy, hyt⟩ := ((ae_restrict_mem measurableSet_ball).and
      (ae_lt_top hmeas hfin)).exists
    exact ⟨y, hy, fun h ↦ hyt.ne (EReal.coe_ennreal_eq_top_iff.1 h)⟩

end Series

/-- **Convergence in `L¹` does not give pointwise convergence for superharmonic functions.** There
are nonnegative superharmonic functions `s_k` on the unit disc `D` of `ℂ` that tend to `0` in
`L¹(D)` while all of them are `⊤` on a dense subset of `D`. So in Hartogs' lemma the inequality
`s(y) ≤ liminf s_k(y)` for the `L¹_loc` limit `s = 0` is strict on a dense set. The functions are
`s_k(y) = (k + 1)⁻¹ ∑ₘ 2^{-(m+1)} log (2 / ‖y - qₘ‖)` for a sequence `qₘ` dense in `D`. -/
theorem exists_isSuperharmonicOn_tendsto_setLIntegral_zero_and_subset_closure_eq_top :
    ∃ s : ℕ → ℂ → ℝ≥0∞,
      (∀ k, IsSuperharmonicOn (fun y ↦ (s k y : EReal)) (ball 0 1)) ∧
      Tendsto (fun k ↦ ∫⁻ y in ball (0 : ℂ) 1, s k y) atTop (𝓝 0) ∧
      ball (0 : ℂ) 1 ⊆ closure {y | ∀ k, s k y = ⊤} := by
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (ball (0 : ℂ) 1)
  set q : ℕ → ℂ := fun m ↦ u m
  have hq : ∀ m, ‖q m‖ ≤ 1 := fun m ↦ (mem_ball_zero_iff.1 (u m).property).le
  set a : ℕ → ℕ → ℝ≥0∞ := fun k m ↦ ((k : ℝ≥0∞) + 1)⁻¹ * 2⁻¹ ^ (m + 1)
  have ha (k : ℕ) : ∑' m, a k m = ((k : ℝ≥0∞) + 1)⁻¹ := by
    simp only [a, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
      ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.2 two_ne_zero), mul_one]
  refine ⟨fun k y ↦ ∑' m, a k m * logPoleKernel (q m) y, fun k ↦ ?_, ?_, ?_⟩
  · refine isSuperharmonicOn_tsum_mul_logPoleKernel ?_ hq
    rw [ha]
    exact ENNReal.inv_ne_top.2 (by simp)
  · have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * π) * ((k : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 0) := by
      have h : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun k ↦ ?_
    simpa only [ha] using setLIntegral_ball_tsum_logPoleKernel_le (a := a k) hq
  · have hdense : ball (0 : ℂ) 1 ⊆ closure (range q) := by
      have h := Subtype.dense_iff.1 hu
      rwa [← range_comp] at h
    refine hdense.trans (closure_mono ?_)
    rintro _ ⟨m, rfl⟩ k
    exact tsum_mul_logPoleKernel_eq_top (by simp [a])

end TauCeti
