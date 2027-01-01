/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moment expansion of the resolvent transform at infinity

For a finite measure `μ` on `ℝ` and `z : ℂ` off the real axis, the resolvent transform
`m_μ(z) = ∫ (x - z)⁻¹ dμ(x)` is Mathlib's `MeasureTheory.resolventTransform` with base field `ℝ`
and values in `ℂ`. If `∫ |x| ^ r dμ < ∞`, then with the moments `m_k = ∫ x ^ k dμ` it has the
finite expansion

`m_μ(z) = -∑_{k < r} m_k z^{-(k+1)} + z^{-r} ∫ x ^ r (x - z)⁻¹ dμ(x)`,

whose remainder is bounded by `∫ |x| ^ r dμ / (|z| ^ r |Im z|)`. Along the imaginary axis the
remainder is `-m_r (iy)^{-(r+1)} + o(y^{-(r+1)})` as `y → ∞`. For `r = 0` this is the total-mass
asymptotic `iy m_μ(iy) → -μ(ℝ)`, which requires no moment assumption.

These expansions are the link between the moments of a measure and its resolvent transform at
infinity, used when the moment method and the resolvent method are compared for spectral measures.

## Main statements

* `Complex.hasSum_resolvent_real`: the geometric series of the kernel `(x - z)⁻¹` in powers of
  `(x - c) / (z - c)`, for `|x - c| < |z - c|`.
* `MeasureTheory.hasSum_resolventTransform_of_ae_norm_le`: the convergent expansion in central
  moments about `c`, for a measure concentrated on `|x - c| ≤ R` and `R < |z - c|`.
* `MeasureTheory.tendsto_resolventTransform_cobounded`: the resolvent transform of a finite measure
  concentrated on `[-r, r]` tends to `0` at infinity.
* `MeasureTheory.tendsto_mul_integral_inv_sub_mul_cobounded`: for such a measure and any `f`,
  `z ∫ (z - x)⁻¹ f(x) dμ(x)` tends to `∫ f dμ` at infinity.
* `MeasureTheory.resolventTransform_add_sum_eq`: the exact expansion, with integral remainder.
* `MeasureTheory.resolventTransform_withDensity_pow` identifies the scaled remainder with the
  transform of `xʳ dμ` when `xʳ` is nonnegative almost everywhere.
* `MeasureTheory.norm_resolventTransform_add_sum_le`: the bound on the remainder.
* `MeasureTheory.tendsto_mul_I_pow_mul_resolventTransform_add_sum`: the sharp asymptotic of the
  remainder along the imaginary axis.
* `MeasureTheory.tendstoUniformlyOn_pow_mul_resolventTransform_add_sum_of_integral_le` gives
  a uniform expansion through order `n` given a uniform bound on the next absolute moment.
* `MeasureTheory.tendsto_mul_I_mul_resolventTransform`: the total-mass asymptotic.
* `MeasureTheory.isProbabilityMeasure_of_tendsto_mul_im_resolventTransform`: mass-one
  recovery from the positive imaginary axis, without assuming finite mass.
* `MeasureTheory.integrable_sq_of_eventually_mul_sub_mul_im_resolventTransform_le`:
  second-moment recovery from an eventually bounded rescaled remainder.

## References

* K. Schmüdgen, *The Moment Problem*, Proposition 7.12 (i), p. 153.

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, §2.4.1 and Appendix B.
-/

public section

noncomputable section

open Complex Filter Finset
open scoped Topology

namespace Complex

/-- The real resolvent kernel is the geometric series
`(x - z)⁻¹ = -∑ₙ (x - c) ^ n (z - c)^(-(n+1))` about any centre `c` with `|x - c| < |z - c|`. -/
theorem hasSum_resolvent_real {z c : ℂ} {x : ℝ} (h : ‖(x : ℂ) - c‖ < ‖z - c‖) :
    HasSum (fun n ↦ -(((x : ℂ) - c) ^ n * (z - c)⁻¹ ^ (n + 1))) (resolvent z x) := by
  have hw : z - c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hr : ‖((x : ℂ) - c) * (z - c)⁻¹‖ < 1 := by
    rwa [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one ((norm_nonneg _).trans_lt h)]
  have hx : (x : ℂ) - z = -((z - c) * (1 - ((x : ℂ) - c) * (z - c)⁻¹)) := by
    rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hw, mul_one]
    ring
  convert (hasSum_geometric_of_norm_lt_one hr).mul_left (-(z - c)⁻¹) using 1
  · ext n
    rw [mul_pow, pow_succ]
    ring
  · rw [resolvent_real_eq_inv, hx, inv_neg, mul_inv, neg_mul]

end Complex

namespace MeasureTheory

variable {μ : Measure ℝ}

/-- **Convergent moment expansion of the resolvent transform.** If a finite measure `μ` on `ℝ` is
concentrated on `|x - c| ≤ R` and `R < |z - c|`, then
`m_μ(z) = -∑ₙ (∫ (x - c) ^ n dμ) (z - c)^(-(n+1))`. -/
theorem hasSum_resolventTransform_of_ae_norm_le [IsFiniteMeasure μ] {z c : ℂ} {R : ℝ}
    (hμ : ∀ᵐ x : ℝ ∂μ, ‖(x : ℂ) - c‖ ≤ R) (hz : R < ‖z - c‖) :
    HasSum (fun n ↦ -(∫ x, ((x : ℂ) - c) ^ n ∂μ) * (z - c)⁻¹ ^ (n + 1))
      (resolventTransform μ z) := by
  -- Dominate the terms by a geometric series with nonnegative ratio `max R 0 / |z - c|`.
  set R' := max R 0
  have hρ : R' * ‖z - c‖⁻¹ < 1 := by
    rcases (norm_nonneg (z - c)).eq_or_lt with h | h
    · simp [← h]
    · rw [← div_eq_mul_inv, div_lt_one h]
      exact max_lt hz h
  simp_rw [← integral_neg, ← integral_mul_const, neg_mul]
  rw [resolventTransform_apply]
  refine hasSum_integral_of_dominated_convergence (fun n _ ↦ R' ^ n * ‖z - c‖⁻¹ ^ (n + 1))
    (fun n ↦ by fun_prop) (fun n ↦ ?_) (ae_of_all _ fun _ ↦ ?_) (integrable_const _) ?_
  · filter_upwards [hμ] with x hx
    rw [norm_neg, norm_mul, norm_pow, norm_pow, norm_inv]
    gcongr
    exact hx.trans (le_max_left R 0)
  · simpa only [pow_succ, mul_pow, ← mul_assoc] using
      ((summable_geometric_of_lt_one (by positivity) hρ).mul_right ‖z - c‖⁻¹)
  · filter_upwards [hμ] with x hx
    exact Complex.hasSum_resolvent_real (hx.trans_lt hz)

/-- **Decay of the resolvent transform at infinity.** If a finite measure `μ` on `ℝ` is
concentrated on `[-r, r]`, then `m_μ(z) → 0` as `|z| → ∞`. -/
theorem tendsto_resolventTransform_cobounded [IsFiniteMeasure μ] {r : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) : Tendsto (resolventTransform μ) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hr : Tendsto (fun z : ℂ ↦ ‖z‖ - r) (Bornology.cobounded ℂ) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-r) tendsto_norm_cobounded_atTop
  refine squeeze_zero_norm' ?_ (by simpa using hr.inv_tendsto_atTop.mul_const (μ.real Set.univ))
  filter_upwards [hr.eventually_gt_atTop 0] with z hz
  rw [resolventTransform_apply]
  refine norm_integral_le_of_norm_le_const (hμ.mono fun x hx ↦ ?_)
  rw [resolvent_real_eq_inv, norm_inv, norm_sub_rev]
  refine inv_anti₀ hz ((sub_le_sub_left ?_ _).trans (norm_sub_norm_le z x))
  rwa [Complex.norm_real, Real.norm_eq_abs]

/-- **Leading term at infinity of a weighted Cauchy integral.** If a measure `μ` on `ℝ` is
concentrated on `[-r, r]`, then `z ∫ (z - x)⁻¹ f(x) dμ(x) → ∫ f dμ` as `|z| → ∞` in `ℝ` or `ℂ`. If
`f` is not integrable, both integrals are `0` for large `z`. -/
theorem tendsto_mul_integral_inv_sub_mul_cobounded {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (f : ℝ → 𝕜) :
    Tendsto (fun z : 𝕜 ↦ z * ∫ x : ℝ, (z - (x : 𝕜))⁻¹ * f x ∂μ) (Bornology.cobounded 𝕜)
      (𝓝 (∫ x, f x ∂μ)) := by
  by_cases hf : Integrable f μ
  swap
  · -- `f` is the integrand times the bounded function `z - x`, so neither is integrable
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop r] with z hz
    rw [integral_undef hf, integral_undef, mul_zero]
    refine fun h ↦ hf ((h.bdd_mul (c := ‖z‖ + r) (f := fun x : ℝ ↦ z - (x : 𝕜))
      (by fun_prop) ?_).congr ?_)
    · filter_upwards [hμ] with x hx
      refine (norm_sub_le _ _).trans ?_
      rw [RCLike.norm_ofReal]
      gcongr
    · filter_upwards [hμ] with x hx
      refine mul_inv_cancel_left₀ (sub_ne_zero.2 ?_) _
      rintro rfl
      exact hz.not_ge (by rwa [RCLike.norm_ofReal])
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * ‖f x‖)
    (.of_forall fun z ↦ ?_) ?_ (hf.norm.const_mul 2) (ae_of_all _ fun x ↦ ?_)
  · exact (AEStronglyMeasurable.mul (by fun_prop) hf.aestronglyMeasurable).const_mul z
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max (2 * r) 0)] with z hz
    filter_upwards [hμ] with x hx
    -- `|x| ≤ |z| / 2`, so `|z| ≤ 2 |z - x|`
    have h := norm_sub_norm_le z (x : 𝕜)
    rw [RCLike.norm_ofReal] at h
    have h2 : ‖z‖ ≤ 2 * ‖z - x‖ := by linarith [(le_max_left _ _).trans_lt hz]
    rw [← mul_assoc, norm_mul, norm_mul, norm_inv, ← div_eq_mul_inv]
    gcongr
    exact (div_le_iff₀ (by linarith [(le_max_right _ _).trans_lt hz])).2 h2
  · have h : Tendsto (fun z : 𝕜 ↦ (1 - (x : 𝕜) * z⁻¹)⁻¹ * f x) (Bornology.cobounded 𝕜)
        (𝓝 (f x)) := by
      simpa using (((tendsto_inv₀_cobounded.const_mul (x : 𝕜)).const_sub 1).inv₀
        (by simp)).mul_const (f x)
    refine h.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : 𝕜)] with z hz
    rw [show 1 - (x : 𝕜) * z⁻¹ = z⁻¹ * (z - x) by field_simp, mul_inv, inv_inv, mul_assoc]

/-- The geometric expansion of the real resolvent kernel in powers of `z⁻¹`. -/
private lemma resolvent_add_sum_eq {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx : (x : ℂ) ≠ z)
    (r : ℕ) :
    resolvent z x + ∑ k ∈ range r, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) =
      z⁻¹ ^ r * ((x : ℂ) ^ r * resolvent z x) := by
  have hxz := sub_ne_zero.mpr hx
  have hg := geom_sum_mul ((x : ℂ) * z⁻¹) r
  simp_rw [pow_succ, ← mul_assoc, ← sum_mul, ← mul_pow]
  rw [resolvent_real_eq_inv]
  field_simp at hg ⊢
  linear_combination hg

/-- The exact resolvent expansion needs only the moments below order `r` if the kernel
is integrable and its pole is avoided almost everywhere. -/
theorem resolventTransform_add_sum_eq_of_integrable {r : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hne : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ≠ z) (hi : Integrable (resolvent z) μ)
    (hm : ∀ k < r, Integrable (fun x : ℝ ↦ x ^ k) μ) :
    resolventTransform μ z + ∑ k ∈ range r, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1) =
      z⁻¹ ^ r * ∫ x, (x : ℂ) ^ r * resolvent z x ∂μ := by
  have hk (k : ℕ) (hk : k ∈ range r) :
      Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * z⁻¹ ^ (k + 1)) μ := by
    simpa using
      ((hm k (mem_range.mp hk)).ofReal (𝕜 := ℂ)).mul_const (z⁻¹ ^ (k + 1))
  have hsum (k : ℕ) : ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1) =
      ∫ x, (x : ℂ) ^ k * z⁻¹ ^ (k + 1) ∂μ := by
    rw [integral_mul_const, ← integral_complex_ofReal]
    push_cast
    rfl
  simp_rw [hsum, resolventTransform_apply, ← integral_finsetSum _ hk,
    ← integral_add hi (integrable_finsetSum _ hk), ← integral_const_mul]
  exact integral_congr_ae (hne.mono fun _ hx ↦ resolvent_add_sum_eq hz hx r)

/-- **Finite moment expansion of the resolvent transform.** If `μ` is a finite measure on `ℝ`
with finite `r`th absolute moment and `z` is off the real axis, then
`m_μ(z) + ∑_{k < r} m_k z^{-(k+1)} = z^{-r} ∫ x ^ r (x - z)⁻¹ dμ(x)`. -/
theorem resolventTransform_add_sum_eq [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun x : ℝ ↦ x ^ r) μ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform μ z + ∑ k ∈ range r, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1) =
      z⁻¹ ^ r * ∫ x, (x : ℂ) ^ r * resolvent z x ∂μ := by
  refine resolventTransform_add_sum_eq_of_integrable (fun h ↦ hz (by simp [h]))
    (ae_of_all _ fun x hx ↦ hz (by rw [← hx, ofReal_im]))
    (integrable_resolvent_of_im_ne_zero hz) ?_
  intro k hk
  have hnorm := integrable_norm_pow_of_le (f := id) aestronglyMeasurable_id
    hk.le (by simpa only [id, norm_pow] using hr.norm)
  exact (integrable_norm_iff (by fun_prop)).mp (by simpa only [id, norm_pow] using hnorm)

/-- Multiplication of the measure by `xʳ` when `xʳ ≥ 0` almost everywhere removes the first
`r` terms from the resolvent expansion and shifts the remaining orders down by `r`. -/
theorem resolventTransform_withDensity_pow [IsFiniteMeasure μ] {r : ℕ}
    (hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ r)
    (hr : Integrable (fun x : ℝ ↦ x ^ r) μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (μ.withDensity fun x ↦ ENNReal.ofReal (x ^ r)) z =
      z ^ r * (resolventTransform μ z +
        ∑ k ∈ range r, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1)) := by
  have hz' : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [resolventTransform_add_sum_eq hr hz, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hz')]
  rw [resolventTransform_apply,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) hnn]
  simp [Complex.real_smul]

/-- The remainder integral `∫ x ^ r (x - z)⁻¹ dμ(x)` is bounded by `∫ |x| ^ r dμ / |Im z|`. -/
theorem norm_integral_pow_mul_resolvent_le {r : ℕ} (hr : Integrable (fun x : ℝ ↦ x ^ r) μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ x, (x : ℂ) ^ r * resolvent z x ∂μ‖ ≤ (∫ x, |x| ^ r ∂μ) / |z.im| := by
  rw [← integral_div]
  have habs : Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
    simpa only [Real.norm_eq_abs, abs_pow] using hr.norm
  refine norm_integral_le_of_norm_le (habs.div_const _) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, div_eq_mul_inv, resolvent_real_eq_inv,
    norm_inv]
  gcongr
  simpa using abs_im_le_norm ((x : ℂ) - z)

/-- **Remainder bound for the moment expansion.** If `μ` is a finite measure on `ℝ` with finite
`r`th absolute moment and `z` is off the real axis, then
`‖m_μ(z) + ∑_{k < r} m_k z^{-(k+1)}‖ ≤ ∫ |x| ^ r dμ / (|z| ^ r |Im z|)`. -/
theorem norm_resolventTransform_add_sum_le [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun x : ℝ ↦ x ^ r) μ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform μ z + ∑ k ∈ range r, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1)‖ ≤
      (∫ x, |x| ^ r ∂μ) / (‖z‖ ^ r * |z.im|) := by
  rw [resolventTransform_add_sum_eq hr hz, norm_mul, norm_pow, norm_inv, mul_comm (‖z‖ ^ r),
    ← div_div, div_eq_inv_mul _ (‖z‖ ^ r), inv_pow]
  gcongr
  exact norm_integral_pow_mul_resolvent_le hr hz

/-- Along the imaginary axis, `iy (x - iy)⁻¹` tends to `-1` as `y → ∞`. -/
private lemma tendsto_mul_I_mul_resolvent (x : ℝ) :
    Tendsto (fun y : ℝ ↦ y * I * resolvent (y * I) x) atTop (𝓝 (-1)) := by
  have hinv : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h : Tendsto (fun y : ℝ ↦ I / ((x : ℂ) * (y : ℂ)⁻¹ - I)) atTop (𝓝 (-1)) := by
    simpa [Pi.div_def] using tendsto_const_nhds (x := I) |>.div
      ((tendsto_const_nhds (x := (x : ℂ))).mul hinv |>.sub (tendsto_const_nhds (x := I)))
      (by simp)
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  rw [resolvent_real_eq_inv]
  field_simp

/-- **Sharp remainder asymptotic along the imaginary axis.** If `μ` is a finite measure on `ℝ`
with finite `r`th absolute moment, then
`(iy) ^ (r + 1) (m_μ(iy) + ∑_{k < r} m_k (iy)^{-(k+1)}) → -m_r` as `y → ∞`; that is,
`m_μ(iy) = -∑_{k ≤ r} m_k (iy)^{-(k+1)} + o(y^{-(r+1)})`. -/
theorem tendsto_mul_I_pow_mul_resolventTransform_add_sum [IsFiniteMeasure μ] {r : ℕ}
    (hr : Integrable (fun x : ℝ ↦ x ^ r) μ) :
    Tendsto (fun y : ℝ ↦ (y * I) ^ (r + 1) * (resolventTransform μ (y * I) +
        ∑ k ∈ range r, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-((∫ x, x ^ r ∂μ : ℝ) : ℂ))) := by
  have hlim : Tendsto (fun y : ℝ ↦ ∫ x, (x : ℂ) ^ r * (y * I * resolvent (y * I) x) ∂μ) atTop
      (𝓝 (∫ x, (x : ℂ) ^ r * (-1) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |x| ^ r)
      (Eventually.of_forall fun y ↦ by fun_prop) ?_
      (by simpa only [Real.norm_eq_abs, abs_pow] using hr.norm)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (tendsto_mul_I_mul_resolvent x))
    filter_upwards [eventually_ne_atTop 0] with y _
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, resolvent_real_eq_inv, norm_mul,
      norm_inv, ← div_eq_mul_inv]
    refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (norm_nonneg _))
    simpa using abs_im_le_norm ((x : ℂ) - y * I)
  have hval : ∫ x, (x : ℂ) ^ r * (-1) ∂μ = -((∫ x, x ^ r ∂μ : ℝ) : ℂ) := by
    rw [integral_mul_const, ← integral_complex_ofReal]
    push_cast
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  have hz : (y * I : ℂ).im ≠ 0 := by simpa using hy
  have hyI : ((y : ℂ) * I) ^ r ≠ 0 := pow_ne_zero _ (by simpa using hy)
  rw [resolventTransform_add_sum_eq hr hz]
  calc _ = ∫ x, y * I * ((x : ℂ) ^ r * resolvent (y * I) x) ∂μ := by congr 1; ext x; ring
    _ = _ := by rw [integral_const_mul, inv_pow, pow_succ]; field_simp

/-- **Total-mass asymptotic of the resolvent transform.** For every finite measure `μ` on `ℝ`,
`iy m_μ(iy) → -μ(ℝ)` as `y → ∞`. -/
theorem tendsto_mul_I_mul_resolventTransform [IsFiniteMeasure μ] :
    Tendsto (fun y : ℝ ↦ y * I * resolventTransform μ (y * I)) atTop
      (𝓝 (-(μ.real Set.univ : ℂ))) := by
  simpa using tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := μ) (r := 0) (by simp)

/-- If `t Im m_μ(it)` tends to one as `t → ∞`, then `μ` is a probability measure.
No finiteness assumption is needed. -/
theorem isProbabilityMeasure_of_tendsto_mul_im_resolventTransform
    (h : Tendsto (fun t : ℝ ↦ t * (resolventTransform μ (t * I)).im) atTop (𝓝 1)) :
    IsProbabilityMeasure μ := by
  let K (t x : ℝ) := t ^ 2 / (x ^ 2 + t ^ 2)
  have hkernel : (fun t : ℝ ↦ ∫ x, K t x ∂μ) =ᶠ[atTop]
      (fun t : ℝ ↦ t * (resolventTransform μ (t * I)).im) := by
    filter_upwards [h.eventually_const_lt zero_lt_one] with t ht
    have hint : Integrable (resolvent (R := ℝ) (t * I)) μ := by
      by_contra hn
      simp [resolventTransform_apply, integral_undef hn] at ht
    rw [im_resolventTransform_of_integrable hint, ← integral_const_mul]
    simp [K, sq, mul_div_assoc]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x, K t x ∂μ) atTop (𝓝 1) := h.congr' hkernel.symm
  have hint : ∀ᶠ t : ℝ in atTop, Integrable (K t) μ := by
    filter_upwards [hlim.eventually_const_lt zero_lt_one] with t ht
    by_contra hn
    rw [integral_undef hn] at ht
    exact (lt_irrefl 0) ht
  have hone : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    TauCeti.integrable_of_tendsto_of_integral_le hint
      (.of_forall fun t ↦ ae_of_all _ fun x ↦ by dsimp [K]; positivity)
      (ae_of_all _ Real.tendsto_sq_div_sq_add_sq_atTop)
      (hlim.eventually_le_const one_lt_two).frequently
  have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hone
  have hmass : Tendsto (fun t : ℝ ↦ t * (resolventTransform μ (t * I)).im)
      atTop (𝓝 (μ.real Set.univ)) := by
    have hcomplex := tendsto_mul_I_mul_resolventTransform (μ := μ)
    simpa [Function.comp_def] using ((continuous_re.tendsto _).comp hcomplex).neg
  exact isProbabilityMeasure_iff_real.mpr (tendsto_nhds_unique hmass h)

/-- A finite real measure has finite second moment if
`t² (μ(ℝ) - t Im m_μ(it))` is eventually bounded above as `t → ∞`. -/
theorem integrable_sq_of_eventually_mul_sub_mul_im_resolventTransform_le [IsFiniteMeasure μ]
    {C : ℝ} (h : ∀ᶠ t : ℝ in atTop,
      t ^ 2 * (μ.real Set.univ - t * (resolventTransform μ (t * I)).im) ≤ C) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  let G (t x : ℝ) := t ^ 2 * (x ^ 2 / (x ^ 2 + t ^ 2))
  have hG₀ (t x : ℝ) : 0 ≤ G t x := by dsimp [G]; positivity
  have hint (t : ℝ) : Integrable (G t) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold G; fun_prop))
      (t ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hG₀ t x)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  have hpoint (x : ℝ) : Tendsto (fun t ↦ G t x) atTop (𝓝 (x ^ 2)) := by
    simpa only [G, one_mul, ← mul_div_assoc, div_mul_eq_mul_div₀] using
      (Real.tendsto_sq_div_sq_add_sq_atTop x).mul_const (x ^ 2)
  refine TauCeti.integrable_of_tendsto_of_integral_le (F := G) (D := C) (.of_forall hint)
    (.of_forall fun t ↦ ae_of_all _ (hG₀ t)) (ae_of_all _ hpoint) ?_
  refine Eventually.frequently ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ), h] with t ht hbound
  simpa only [G, integral_const_mul,
    integral_sq_div_sq_add_sq_eq_sub_mul_im_resolventTransform ht] using hbound

variable {s : ℕ → ℝ}

/-- On the positive imaginary axis, the resolvent remainder
`y^(n+1) (m_μ(iy) + ∑_{k ≤ n} sₖ (iy)^{-(k+1)})` tends to zero as `y → ∞`, uniformly
over finite measures sharing moments through order `n` with uniformly bounded absolute
moment of order `n + 1`. -/
theorem tendstoUniformlyOn_pow_mul_resolventTransform_add_sum_of_integral_le
    (n : ℕ) {S : Set (Measure ℝ)} {C : ℝ}
    (hS : ∀ μ ∈ S, IsFiniteMeasure μ ∧ (∀ k ≤ n, ∫ x, x ^ k ∂μ = s k) ∧
      Integrable (fun x : ℝ ↦ x ^ (n + 1)) μ ∧ (∫ x, |x| ^ (n + 1) ∂μ) ≤ C) :
    TendstoUniformlyOn (fun (y : ℝ) (μ : Measure ℝ) ↦ (y : ℂ) ^ (n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range (n + 1), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      (fun _ ↦ 0) atTop S := by
  have ht : Tendsto (fun y : ℝ ↦ C / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine TauCeti.tendstoUniformlyOn_of_dist_le ht ?_
  filter_upwards [eventually_gt_atTop 0] with y hy₀ ν hν
  obtain ⟨hfin, hm, hr, hbound⟩ := hS ν hν
  have hz : (y * I : ℂ).im ≠ 0 := by simpa using hy₀.ne'
  have hb := norm_resolventTransform_add_sum_le hr hz
  rw [sum_congr (s₁ := range (n + 1)) rfl (fun k hk ↦ congrArg
    (fun t : ℝ ↦ (t : ℂ) * (y * I)⁻¹ ^ (k + 1))
    (hm k (Nat.le_of_lt_succ (mem_range.mp hk))))] at hb
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hy₀, norm_I, mul_one,
    mul_I_im, ofReal_re] at hb
  rw [dist_zero_right, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hy₀]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hy₀.le (n + 1))).trans ?_
  field_simp
  exact hbound

end MeasureTheory
