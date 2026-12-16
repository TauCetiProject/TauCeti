/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
import TauCeti.Analysis.MeanInequalities.SharpAverage

/-!
# The exact endpoint norm of Qiu's projection

On the two-row mixed space with outer exponent infinity and inner exponent
`1 < q < ∞`, the projection averaging the first column has norm
`(1 + (2 ^ (q / (q - 1)) - 1) ^ (1 - q)) ^ (1 / q)`.
The formula holds over both the real and complex scalar fields.

Weighted convexity of the scalar power function gives the upper estimate. The
rows `(t, (1 - t ^ q) ^ (1 / q))` and `(1, 0)`, where
`t = 1 / (2 ^ (q / (q - 1)) - 1)`, attain it.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 313–318.
-/

public noncomputable section

open WithLp
open scoped ENNReal

namespace TauCeti

variable {q : ℝ≥0∞} {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ q)]

private theorem qiuEndpoint_row_le (hq : 1 < q.toReal)
    (u v : WithLp q (𝕜 × 𝕜)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖toLp q ((u.fst + v.fst) / 2, u.snd)‖ ≤
      (1 + (2 ^ (q.toReal / (q.toReal - 1)) - 1) ^ (1 - q.toReal)) ^ (1 / q.toReal) := by
  have hr : 0 < q.toReal := by linarith
  have huq := Real.rpow_le_rpow (norm_nonneg u) hu hr.le
  rw [prod_norm_eq_add hr, one_div, Real.rpow_inv_rpow (by positivity) hr.ne',
    Real.one_rpow] at huq
  have hvq := Real.rpow_le_rpow (norm_nonneg v.fst) ((WithLp.norm_fst_le _ v).trans hv) hr.le
  rw [Real.one_rpow] at hvq
  have hK : 0 ≤ (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ) ^ (1 - q.toReal) := by
    apply Real.rpow_nonneg
    linarith [two_lt_two_rpow_div_sub_one hq]
  rw [prod_norm_eq_add hr]
  apply Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  simp only [toLp_fst, toLp_snd]
  have havg : ‖(u.fst + v.fst) / 2‖ ≤ (‖u.fst‖ + ‖v.fst‖) / 2 := by
    simpa only [norm_div, RCLike.norm_two] using
      div_le_div_of_nonneg_right (norm_add_le u.fst v.fst) (by norm_num : (0 : ℝ) ≤ 2)
  have h := (Real.rpow_le_rpow (norm_nonneg _) havg hr.le).trans
    (add_div_two_rpow_le hq (norm_nonneg u.fst) (norm_nonneg v.fst))
  nlinarith

private theorem norm_qiuProjection_top_le (hq : 1 < q.toReal) :
    ‖qiuProjection ∞ q 𝕜‖ ≤
      (1 + (2 ^ (q.toReal / (q.toReal - 1)) - 1) ^ (1 - q.toReal)) ^ (1 / q.toReal) := by
  have hbase : 0 < (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ) := by
    linarith [two_lt_two_rpow_div_sub_one hq]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx ↦ ?_
  have hu : ‖x.fst‖ ≤ 1 := by simpa only [hx] using WithLp.norm_fst_le _ x
  have hv : ‖x.snd‖ ≤ 1 := by simpa only [hx] using WithLp.norm_snd_le _ x
  rw [qiuProjection_apply, prod_norm_eq_sup]
  simp only [toLp_fst, toLp_snd]
  apply max_le
  · exact qiuEndpoint_row_le hq x.fst x.snd hu hv
  · simpa only [add_comm] using qiuEndpoint_row_le hq x.snd x.fst hv hu

private theorem qiuEndpoint_test_le (hq : 1 < q.toReal) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((t + 1) / 2) ^ q.toReal + 1 - t ^ q.toReal) ^ (1 / q.toReal) ≤
      ‖qiuProjection ∞ q 𝕜‖ := by
  have hr : 0 < q.toReal := by linarith
  have hb : 0 ≤ 1 - t ^ q.toReal := by
    have := Real.rpow_le_rpow ht0 ht1 hr.le
    simpa only [Real.one_rpow, sub_nonneg] using this
  let b : ℝ := (1 - t ^ q.toReal) ^ (1 / q.toReal)
  have hb0 : 0 ≤ b := Real.rpow_nonneg hb _
  have hbr : b ^ q.toReal = 1 - t ^ q.toReal := by
    simp only [b, one_div, Real.rpow_inv_rpow hb hr.ne']
  let x : WithLp ∞ (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
    toLp ∞ (toLp q ((t : 𝕜), (b : 𝕜)), toLp q (1, 0))
  have hrow : ‖toLp q ((t : 𝕜), (b : 𝕜))‖ = 1 := by
    simp only [prod_norm_eq_add hr, toLp_fst, toLp_snd, RCLike.norm_ofReal,
      abs_of_nonneg ht0, abs_of_nonneg hb0, hbr, add_sub_cancel, Real.one_rpow]
  have hx : ‖x‖ = 1 := by
    simp [x, prod_norm_eq_sup, hrow, prod_norm_eq_add hr, Real.zero_rpow hr.ne']
  have hout : (((t + 1) / 2) ^ q.toReal + 1 - t ^ q.toReal) ^ (1 / q.toReal) =
      ‖(qiuProjection ∞ q 𝕜 x).fst‖ := by
    simp only [qiuProjection_apply, x, toLp_fst, toLp_snd, prod_norm_eq_add hr,
      norm_div, RCLike.norm_two]
    have hcast : (t : 𝕜) + 1 = ((t + 1 : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity : 0 ≤ t + 1), RCLike.norm_ofReal,
      abs_of_nonneg hb0, hbr]
    congr 1
    ring
  rw [hout]
  exact (WithLp.norm_fst_le _ _).trans
    (by simpa only [hx, mul_one] using (qiuProjection ∞ q 𝕜).le_opNorm x)

/-- The exact norm of Qiu's coordinate projection with outer exponent infinity and
finite inner exponent strictly larger than one, over either ℝ or ℂ. -/
theorem norm_qiuProjection_top (hq1 : 1 < q) (hq : q ≠ ∞) :
    ‖qiuProjection ∞ q 𝕜‖ =
      (1 + (2 ^ (q.toReal / (q.toReal - 1)) - 1) ^ (1 - q.toReal)) ^ (1 / q.toReal) := by
  have hr : 1 < q.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).mpr hq1
  refine le_antisymm (norm_qiuProjection_top_le hr) ?_
  have hA := two_lt_two_rpow_div_sub_one hr
  have ht0 : 0 ≤ (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have ht1 : (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  have h := qiuEndpoint_test_le (𝕜 := 𝕜) hr ht0 ht1
  have heq := add_one_div_two_rpow_sub_rpow_inv_sub_one hr
  convert h using 2
  linarith

end TauCeti
