/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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

private theorem qiuEndpoint_power {r : ℝ} (hr : 1 < r) :
    (2 ^ (r / (r - 1)) : ℝ) ^ r = 2 ^ r * 2 ^ (r / (r - 1)) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
  congr 1
  field_simp
  ring

private theorem qiuEndpoint_average_le {r : ℝ} (hr : 1 < r) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ((a + c) / 2) ^ r ≤ a ^ r + (2 ^ (r / (r - 1)) - 1) ^ (1 - r) * c ^ r := by
  let A : ℝ := 2 ^ (r / (r - 1))
  have hA : 1 < A := Real.one_lt_rpow (by norm_num) (div_pos (by linarith) (by linarith))
  have hk : 0 < A - 1 := sub_pos.mpr hA
  have hpow : A ^ r = 2 ^ r * A := qiuEndpoint_power hr
  have h := (convexOn_rpow hr.le).2
    (by positivity : 0 ≤ A * a / 2) (by positivity : 0 ≤ A * c / (2 * (A - 1)))
    (by positivity : 0 ≤ 1 / A) (by positivity : 0 ≤ (A - 1) / A)
    (by field_simp; ring : 1 / A + (A - 1) / A = 1)
  simp only [smul_eq_mul] at h
  have havg : 1 / A * (A * a / 2) + (A - 1) / A * (A * c / (2 * (A - 1))) =
      (a + c) / 2 := by field_simp
  rw [havg] at h
  have hexp : (A - 1) ^ (1 - r) = (A - 1) / (A - 1) ^ r := by
    rw [Real.rpow_sub hk, Real.rpow_one]
  rw [hexp]
  convert h using 1
  rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (by positivity) ha,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hc,
    Real.mul_rpow (by norm_num) hk.le, hpow]
  field_simp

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
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
      (div_pos hr (sub_pos.mpr hq))
    linarith
  rw [prod_norm_eq_add hr]
  apply Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  simp only [toLp_fst, toLp_snd]
  have havg : ‖(u.fst + v.fst) / 2‖ ≤ (‖u.fst‖ + ‖v.fst‖) / 2 := by
    simpa only [norm_div, RCLike.norm_two] using
      div_le_div_of_nonneg_right (norm_add_le u.fst v.fst) (by norm_num : (0 : ℝ) ≤ 2)
  have h := (Real.rpow_le_rpow (norm_nonneg _) havg hr.le).trans
    (qiuEndpoint_average_le hq (norm_nonneg u.fst) (norm_nonneg v.fst))
  nlinarith

private theorem norm_qiuProjection_top_le (hq : 1 < q.toReal) :
    ‖qiuProjection ∞ q 𝕜‖ ≤
      (1 + (2 ^ (q.toReal / (q.toReal - 1)) - 1) ^ (1 - q.toReal)) ^ (1 / q.toReal) := by
  have hbase : 0 < (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ) := by
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
      (div_pos (by linarith : 0 < q.toReal) (sub_pos.mpr hq))
    linarith
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx ↦ ?_
  have hu : ‖x.fst‖ ≤ 1 := by simpa only [hx] using WithLp.norm_fst_le _ x
  have hv : ‖x.snd‖ ≤ 1 := by simpa only [hx] using WithLp.norm_snd_le _ x
  rw [qiuProjection_apply, prod_norm_eq_sup]
  simp only [toLp_fst, toLp_snd]
  apply max_le
  · exact qiuEndpoint_row_le hq x.fst x.snd hu hv
  · simpa only [add_comm] using qiuEndpoint_row_le hq x.snd x.fst hv hu

private theorem qiuEndpoint_extremal_value {r : ℝ} (hr : 1 < r) :
    (((2 ^ (r / (r - 1)) - 1)⁻¹ + 1) / 2) ^ r -
      ((2 ^ (r / (r - 1)) - 1)⁻¹ : ℝ) ^ r =
        (2 ^ (r / (r - 1)) - 1) ^ (1 - r) := by
  let A : ℝ := 2 ^ (r / (r - 1))
  have hA : 1 < A := Real.one_lt_rpow (by norm_num) (div_pos (by linarith) (by linarith))
  have hk : 0 < A - 1 := sub_pos.mpr hA
  have havg : ((A - 1)⁻¹ + 1) / 2 = A / (2 * (A - 1)) := by field_simp; ring
  rw [havg, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) hk.le, Real.inv_rpow hk.le,
    Real.rpow_sub hk, Real.rpow_one, qiuEndpoint_power hr]
  field_simp
  ring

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
  have hA : 2 < (2 ^ (q.toReal / (q.toReal - 1)) : ℝ) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      ((lt_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith) :
        1 < q.toReal / (q.toReal - 1))
    simpa only [Real.rpow_one] using this
  have ht0 : 0 ≤ (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have ht1 : (2 ^ (q.toReal / (q.toReal - 1)) - 1 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  have h := qiuEndpoint_test_le (𝕜 := 𝕜) hr ht0 ht1
  have heq := qiuEndpoint_extremal_value hr
  convert h using 2
  linarith

end TauCeti
