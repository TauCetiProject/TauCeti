/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Horizontal

/-!
# Vertical integrals in Perron inversion

On a vertical edge `Re s = c ≠ 0` the mass of the single Perron kernel up to
height `T` is exactly `2 x^c arsinh (T / |c|)`. This grows only logarithmically
in the height, allowing the contour to reach `T = x` in a zero-free half-plane.

In the subtracted Perron contour for an interval `(a, b]`, the distant left edge vanishes
when both endpoints are at least one and the multiplier is sublinear on the edge.
In particular, logarithmic growth suffices.
The left abscissae can approach `−∞` through a sequence avoiding poles; the bound need
not hold in the whole left half-plane. The contour method is from Koukoulopoulos,
*The Distribution of Prime Numbers*, Chapter 8, proof of Theorem 5.1.

For `x ≥ 0` on a fixed line `Re s = c`, the bound
`norm_integral_mul_perronIntegrand_sub_integral_le` controls the change in the vertical integral
when its height increases from `T > 0` to `H ≥ T`. The product of the multiplier and the Perron
integrand is interval integrable over `(-H)..H`, and the multiplier is bounded at almost every
height `t` with `T ≤ |t| ≤ H`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace TauCeti

/-- The exact mass of the Perron kernel between ordinates `-T` and `T` on any
vertical line off the imaginary axis. The integral is oriented when `T < 0`. -/
theorem integral_norm_perronIntegrand {x c : ℝ} (hx : 0 ≤ x) (hc : c ≠ 0) (T : ℝ) :
    (∫ t in -T..T, ‖perronIntegrand x c t‖) = 2 * x ^ c * Real.arsinh (T / |c|) := by
  obtain rfl | hx := hx.eq_or_lt
  · simp [perronIntegrand_zero, Real.zero_rpow hc]
  have hc₀ := abs_pos.mpr hc
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.arsinh (u / |c|))
      (Real.sqrt (c ^ 2 + t ^ 2))⁻¹ t := by
    have he : 1 + (t / |c|) ^ 2 = (c ^ 2 + t ^ 2) / |c| ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
    convert ((hasDerivAt_id' t).div_const |c|).arsinh using 1
    rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hc₀.le, smul_eq_mul]
    field_simp
  have hcont : Continuous (fun t : ℝ ↦ (Real.sqrt (c ^ 2 + t ^ 2))⁻¹) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ Real.sqrt (c ^ 2 + t ^ 2))).inv₀
      fun t ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  simp_rw [norm_perronIntegrand hx, div_eq_mul_inv (x ^ c)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hcont.intervalIntegrable _ _), neg_div, Real.arsinh_neg]
  ring

/-- A bounded multiplier costs its uniform bound times the exact vertical kernel mass. -/
theorem norm_integral_mul_perronIntegrand_le {F : ℂ → ℂ} {x c T M : ℝ}
    (hx : 0 ≤ x) (hc : c ≠ 0) (hT : 0 ≤ T)
    (hM : ∀ t ∈ Icc (-T) T, ‖F (c + t * I)‖ ≤ M) :
    ‖∫ t in -T..T, F (c + t * I) * perronIntegrand x c t‖ ≤
      M * (2 * x ^ c * Real.arsinh (T / |c|)) := by
  rw [← integral_norm_perronIntegrand hx hc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (neg_le_self hT)
    (Eventually.of_forall fun t ht ↦ ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  · obtain rfl | hx := hx.eq_or_lt
    · simp [perronIntegrand_zero]
    exact ((continuous_perronIntegrand hx.ne' hc).norm.const_mul M).intervalIntegrable _ _

/-- Shift a Perron integral between two positive abscissae. Only the horizontal
edges are charged, so the bound has no factor measuring the length of the vertical
edges. The right endpoint supplies the power of `x`. -/
theorem norm_integral_mul_perronIntegrand_sub_le_of_differentiableOn
    {F : ℂ → ℂ} {x σ c T M : ℝ} (hx : 1 < x) (hσ : 0 < σ) (hσc : σ ≤ c) (hT : 0 < T)
    (hd : DifferentiableOn ℂ F (Icc σ c ×ℂ Icc (-T) T))
    (hM : ∀ s : ℂ, s.re ∈ Icc σ c → |s.im| = T → ‖F s‖ ≤ M) :
    ‖(∫ t in -T..T, F (c + t * I) * perronIntegrand x c t) -
      ∫ t in -T..T, F (σ + t * I) * perronIntegrand x σ t‖ ≤
      2 * (M / T * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2))) := by
  let G (s : ℂ) := F s * ((x : ℂ) ^ s / s)
  have hdG : DifferentiableOn ℂ G (Icc σ c ×ℂ Icc (-T) T) := by
    have hp := differentiable_id.const_cpow
      (Or.inl (ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'))
    refine hd.mul (hp.differentiableOn.div differentiableOn_id fun s hs he ↦ ?_)
    exact hσ.not_ge ((mem_reProdIm.mp hs).1.1.trans_eq (by simp [he]))
  have hb {t : ℝ} (ht : |t| = T) :
      ‖∫ u in σ..c, G (u + t * I)‖ ≤
        M / T * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) := by
    refine norm_intervalIntegral_mul_cpow_div_le (f := F) hx hσc fun u hu ↦ ?_
    let s := (u : ℂ) + t * I
    have hs : |s.im| = T := by simpa [s] using ht
    have h := hM s (by simpa [s] using hu) hs
    rw [norm_div]
    exact (div_le_div₀ ((norm_nonneg _).trans h) h hT
      (hs.symm.le.trans (abs_im_le_norm s))).trans
        (le_mul_of_one_le_right (div_nonneg ((norm_nonneg _).trans h) hT.le) (by linarith [hu.2]))
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn G ⟨σ, -T⟩ ⟨c, T⟩
    (by simpa [uIcc_of_le hσc, uIcc_of_le (neg_le_self hT.le)] using hdG)
  have he : I * ((∫ t in -T..T, G (c + t * I)) - ∫ t in -T..T, G (σ + t * I)) =
      (∫ u in σ..c, G (u + T * I)) - ∫ u in σ..c, G (u + (-T) * I) := by
    simp only [smul_eq_mul, ofReal_neg] at hrect
    linear_combination hrect
  simp_rw [perronIntegrand_def]
  rw [← one_mul ‖_‖, ← norm_I, ← norm_mul, he, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb (abs_of_pos hT))
    (by simpa only [ofReal_neg] using hb (t := -T) (by rw [abs_neg, abs_of_pos hT])))

/-- Let `x ≥ 0` and `0 < T ≤ H`, let the product of `F` and the Perron integrand on the line
`Re s = c` be interval integrable over `(-H)..H`, and let `F` be bounded by `B` in modulus at
almost every height `t` with `T ≤ |t| ≤ H`. The integrals of this product over `(-H)..H` and
`(-T)..T` differ by at most the total length `2 * (H - T)` of the two added segments times
`B * (x ^ c / T)`. -/
theorem norm_integral_mul_perronIntegrand_sub_integral_le {F : ℂ → ℂ} {x c T H B : ℝ}
    (hx : 0 ≤ x) (hT : 0 < T) (hH : T ≤ H)
    (hF : IntervalIntegrable (fun t : ℝ ↦ F (c + t * I) * perronIntegrand x c t) volume (-H) H)
    (hB : ∀ᵐ t : ℝ, T ≤ |t| → |t| ≤ H → ‖F (c + t * I)‖ ≤ B) :
    ‖(∫ t in (-H)..H, F (c + t * I) * perronIntegrand x c t) -
        ∫ t in (-T)..T, F (c + t * I) * perronIntegrand x c t‖ ≤
      2 * B * (x ^ c / T) * (H - T) := by
  have hbound : ∀ᵐ t : ℝ, T ≤ |t| → |t| ≤ H →
      ‖F (c + t * I) * perronIntegrand x c t‖ ≤ B * (x ^ c / T) := by
    filter_upwards [hB] with t hFt hTt htH
    exact norm_mul_le_of_le (hFt hTt htH) (norm_perronIntegrand_le_of_le_abs hx hT hTt)
  have hbound_neg := (quasiMeasurePreserving_neg (volume : Measure ℝ)).ae hbound
  have hsub : uIcc (-T) T ⊆ uIcc (-H) H :=
    uIcc_subset_uIcc (mem_uIcc_of_le (neg_le_neg hH) (by linarith))
      (mem_uIcc_of_le (by linarith) hH)
  rw [intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add hF (hF.mono_set hsub),
    ← abs_of_nonneg (sub_nonneg.mpr hH)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hbound, hbound_neg] with t hpos hneg ht
  rw [uIoc_of_le hH] at ht
  have habs : |t| = t := abs_of_pos (hT.trans ht.1)
  have hTt : T ≤ |t| := ht.1.le.trans_eq habs.symm
  have htH : |t| ≤ H := habs.trans_le ht.2
  exact (norm_add_le_of_le (hneg (by rwa [abs_neg]) (by rwa [abs_neg]))
    (hpos hTt htH)).trans_eq (by ring)

/-- An almost-everywhere linear growth bound in `‖s‖` for the multiplier cancels the divisor `s`
on a vertical segment. The bound is the segment length times the sum of the two endpoint powers,
scaled by the growth constant. -/
theorem norm_integral_mul_sub_perronIntegrand_le {F : ℂ → ℂ} {a b c u v : ℝ} {C : ℝ≥0}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ᵐ t : ℝ ∂volume.restrict (uIoc u v),
      ‖F ((c : ℂ) + t * I)‖ ≤ C * ‖(c : ℂ) + t * I‖) :
    ‖∫ t in u..v, F ((c : ℂ) + t * I) *
        (perronIntegrand b c t - perronIntegrand a c t)‖ ≤
      C * (b ^ c + a ^ c) * |v - u| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp ?_)
  filter_upwards [hF] with t ht
  let s : ℂ := (c : ℂ) + t * I
  have hs : s.re = c := by simp [s]
  have hpow (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ) ^ s‖ ≤ x ^ c := by
    simpa [norm_real, abs_of_nonneg hx, arg_ofReal_of_nonneg hx, hs] using norm_cpow_le (x : ℂ) s
  rw [perronIntegrand_def, perronIntegrand_def, ← sub_div, norm_mul, norm_div]
  calc
    _ ≤ ((C : ℝ) * ‖s‖) * (‖(b : ℂ) ^ s - (a : ℂ) ^ s‖ / ‖s‖) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ C * ‖(b : ℂ) ^ s - (a : ℂ) ^ s‖ := by
      by_cases h : ‖s‖ = 0
      · rw [h, mul_zero, zero_mul]
        positivity
      · rw [mul_assoc, mul_div_cancel₀ _ h]
    _ ≤ C * (b ^ c + a ^ c) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hpow b hb) (hpow a ha))) C.coe_nonneg

/-- Along any family of vertical segments whose abscissae tend to `−∞`, the subtracted
Perron integral tends to zero if the multiplier grows at most linearly in `‖s‖` almost everywhere
on each segment. The counting endpoints exceed one, and the ordinate interval is fixed. -/
theorem tendsto_integral_mul_sub_perronIntegrand {ι : Type*} {l : Filter ι} {c : ι → ℝ}
    {F : ℂ → ℂ} {a b u v : ℝ} {C : ℝ≥0} (ha : 1 < a) (hb : 1 < b) (hc : Tendsto c l atBot)
    (hF : ∀ᶠ j in l, ∀ᵐ t : ℝ ∂volume.restrict (uIoc u v),
      ‖F ((c j : ℂ) + t * I)‖ ≤ C * ‖(c j : ℂ) + t * I‖) :
    Tendsto (fun j ↦ ∫ t in u..v, F ((c j : ℂ) + t * I) *
      (perronIntegrand b (c j) t - perronIntegrand a (c j) t)) l (𝓝 0) := by
  have hpow (x : ℝ) (hx : 1 < x) : Tendsto (fun j ↦ x ^ c j) l (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one x hx).comp hc
  have hbound : Tendsto (fun j ↦ (C : ℝ) * (b ^ c j + a ^ c j) * |v - u|) l (𝓝 0) := by
    simpa using (((hpow b hb).add (hpow a ha)).const_mul (C : ℝ)).mul_const |v - u|
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hF] with j hj
  exact norm_integral_mul_sub_perronIntegrand_le (zero_le_one.trans ha.le)
    (zero_le_one.trans hb.le) hj

/-- On a family of vertical segments with eventually nonpositive abscissae, the subtracted
Perron integral tends to zero under uniform sublinear growth: for every `ε > 0`, eventually
`‖F s‖ ≤ ε * ‖s‖` almost everywhere on the segment. The counting endpoints can equal one. -/
theorem tendsto_integral_mul_sub_perronIntegrand_of_sublinear_bound
    {ι : Type*} {l : Filter ι} {c : ι → ℝ} {F : ℂ → ℂ} {a b u v : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : ∀ᶠ j in l, c j ≤ 0)
    (hF : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ᵐ t : ℝ ∂volume.restrict (uIoc u v),
      ‖F ((c j : ℂ) + t * I)‖ ≤ ε * ‖(c j : ℂ) + t * I‖) :
    Tendsto (fun j ↦ ∫ t in u..v, F ((c j : ℂ) + t * I) *
      (perronIntegrand b (c j) t - perronIntegrand a (c j) t)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hε : 0 < δ / (2 * |v - u| + 1) := div_pos hδ (by positivity)
  let ε : ℝ≥0 := ⟨_, hε.le⟩
  have hε_def : (ε : ℝ) = δ / (2 * |v - u| + 1) := rfl
  filter_upwards [hc, hF ε hε] with j hj hFj
  rw [dist_zero_right]
  calc
    _ ≤ ε * (b ^ c j + a ^ c j) * |v - u| :=
      norm_integral_mul_sub_perronIntegrand_le (zero_le_one.trans ha) (zero_le_one.trans hb) hFj
    _ ≤ ε * 2 * |v - u| := by
      gcongr
      exact (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hb hj)
        (Real.rpow_le_one_of_one_le_of_nonpos ha hj)).trans_eq (by norm_num)
    _ < δ := by
      rw [hε_def, mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith

/-- The distant vertical side of the subtracted Perron contour tends to zero under the
logarithmic growth bound for a Dirichlet logarithmic derivative, imposed almost everywhere on
successive segments. The abscissae may be restricted to negative half-integers, and the counting
endpoints may equal one. -/
theorem tendsto_integral_mul_sub_perronIntegrand_of_log_bound
    {ι : Type*} {l : Filter ι} {c : ι → ℝ} {F : ℂ → ℂ} {a b u v : ℝ} {q : ℕ} {C : ℝ≥0}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : Tendsto c l atBot)
    (hF : ∀ᶠ j in l, ∀ᵐ t : ℝ ∂volume.restrict (uIoc u v),
      ‖F ((c j : ℂ) + t * I)‖ ≤ C * Real.log (q * (‖(c j : ℂ) + t * I‖ + 2))) :
    Tendsto (fun j ↦ ∫ t in u..v, F ((c j : ℂ) + t * I) *
      (perronIntegrand b (c j) t - perronIntegrand a (c j) t)) l (𝓝 0) := by
  -- Apply the scalar logarithm-over-affine limit before bounding it uniformly on each segment.
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (q * (r + 2)) / r) atTop (𝓝 0) := by
    by_cases hq : q = 0
    · simp [hq]
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have harg : Tendsto (fun r : ℝ ↦ (q : ℝ) * (r + 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hq'
    convert (Real.tendsto_pow_log_div_mul_add_atTop (1 / (q : ℝ)) (-2) 1 (by positivity)).comp
      harg using 1
    ext r
    dsimp
    rw [pow_one]
    congr 1
    field_simp
    ring
  refine tendsto_integral_mul_sub_perronIntegrand_of_sublinear_bound ha hb
    (hc.eventually (eventually_le_atBot 0)) fun ε hε ↦ ?_
  have hlim : Tendsto (fun r : ℝ ↦ (C : ℝ) * (Real.log (q * (r + 2)) / r)) atTop (𝓝 0) := by
    simpa using hlog.const_mul (C : ℝ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  filter_upwards [hF, hc.eventually (eventually_le_atBot (-max R 1))] with j hFj hj
  filter_upwards [hFj] with t ht
  let s : ℂ := (c j : ℂ) + t * I
  have hs : -c j ≤ ‖s‖ := by
    simpa [s] using (neg_le_abs s.re).trans (abs_re_le_norm s)
  have hnorm : max R 1 ≤ ‖s‖ := (le_neg.mpr hj).trans hs
  have hsmall := hR ‖s‖ ((le_max_left R 1).trans hnorm)
  rw [← mul_div_assoc, div_lt_iff₀ (zero_lt_one.trans_le ((le_max_right R 1).trans hnorm))]
    at hsmall
  exact ht.trans hsmall.le

end TauCeti
