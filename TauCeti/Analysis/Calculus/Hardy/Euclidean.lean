/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Inequalities.Hardy.Euclidean
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Hardy's inequality in a Euclidean space

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure. For a
compactly supported `C¹` function `ζ` on `E` and `n ≥ 3`,

`((n - 2) / 2)² ∫ |x|⁻² ζ(x)² dx ≤ ∫ |Dζ(x)|² dx`,

with the left side read as an extended integral. This is the case `p = 2`, `s = 0` of
`TauCeti.hardy_fderiv_rpow_weight_le`. In dimension at most two the weighted integral
is infinite as soon as `ζ(0) ≠ 0`, ruling out any positive Hardy coefficient.

## Main results

* `TauCeti.ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le`: Hardy's inequality in dimension `n ≥ 3`.
* `TauCeti.lintegral_inv_enorm_sq_mul_sq_eq_top`: `∫ |x|⁻² ζ² = ∞` in dimension at most two
  when `ζ(0) ≠ 0`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  Theorem 330.
* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1.
-/

public section

open MeasureTheory Set Metric Module
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Hardy's inequality in `ℝⁿ`, `n ≥ 3`.** For a compactly supported `C¹` function `ζ` on a
finite-dimensional real normed space of dimension `n ≥ 3` and an additive Haar measure,
`((n - 2) / 2)² ∫ |x|⁻² ζ² ≤ ∫ |Dζ|²`, as extended integrals. -/
theorem ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 3 ≤ finrank ℝ E) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
    ENNReal.ofReal ((((finrank ℝ E : ℝ) - 2) / 2) ^ 2) *
        ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) ∂μ := by
  have hd : 0 < finrank ℝ E := by omega
  have : FiniteDimensional ℝ E := .of_finrank_pos hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have h := hardy_fderiv_rpow_weight_le (μ := μ) (p := 2) (s := 0) one_le_two hζ
    (.inl ⟨by linarith, hc⟩)
  have hL : ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ =
      ∫⁻ x, ‖ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((0 : ℝ) - 2)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    rw [ENNReal.rpow_two, ← ofReal_norm (ζ x), Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, zero_sub, Real.rpow_neg (norm_nonneg _),
      Real.rpow_two, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.2 (norm_nonneg _)),
      ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hx), ofReal_norm, mul_comm]
  have hR : ∫⁻ x, ‖fderiv ℝ ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.rpow_two, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have hC : (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * (2 / |(finrank ℝ E : ℝ) + 0 - 2|) ^ (2 : ℝ) =
      1 := by
    have h2 : (0 : ℝ) < finrank ℝ E - 2 := by linarith
    rw [add_zero, abs_of_pos h2, Real.rpow_two, ← mul_pow, div_mul_div_comm, mul_comm 2,
      div_self (mul_pos h2 two_pos).ne', one_pow]
  rw [hL, ← hR]
  calc _ ≤ ENNReal.ofReal ((((finrank ℝ E : ℝ) - 2) / 2) ^ 2) *
        (ENNReal.ofReal ((2 / |(finrank ℝ E : ℝ) + 0 - 2|) ^ (2 : ℝ)) *
          ∫⁻ x, ‖fderiv ℝ ζ x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (0 : ℝ)) ∂μ) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hC, ENNReal.ofReal_one,
      one_mul]

private theorem lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  set c : ℝ := ζ 0 ^ 2 / 4 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x ∈ ball (0 : E) δ, c ≤ ζ x ^ 2 := by
    have hlim : Filter.Tendsto (fun x ↦ ζ x ^ 2) (𝓝 0) (𝓝 (ζ 0 ^ 2)) := (hζ.pow 2).tendsto
    have hlt : c < ζ 0 ^ 2 := by rw [hc_def]; linarith [pow_pos (abs_pos.2 h0) 2, sq_abs (ζ 0)]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hlim.eventually (lt_mem_nhds hlt))
    exact ⟨δ, hδ, fun x hx ↦ (h x hx).le⟩
  have hkernel : ∫⁻ x in ball (0 : E) δ, ‖x‖ₑ⁻¹ ^ 2 ∂μ = ∞ := by
    have hs : (-2 : ℝ) ≤ -(finrank ℝ E : ℝ) := by
      have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith
    have h := setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ)
      (Ω := ball (0 : E) δ) (x := 0) hs (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hδ)
    simpa only [zero_sub, eNorm_neg, ENNReal.rpow_neg, ENNReal.rpow_two, ENNReal.inv_pow] using h
  have htop : ∫⁻ x in ball (0 : E) δ, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal c ∂μ = ∞ := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hkernel,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hc).ne']
  refine eq_top_mono ?_ htop
  exact (setLIntegral_mono' measurableSet_ball fun x hx ↦
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hball x hx))).trans
      (setLIntegral_le_lintegral _ _)

omit [Nontrivial E] in
/-- **Divergence of the inverse-square integral in dimension at most two.** If `ζ` is
continuous at the origin with `ζ 0 ≠ 0`, then `∫ |x|⁻² ζ² = ∞` in a space of dimension
at most two. -/
theorem lintegral_inv_enorm_sq_mul_sq_eq_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  by_cases hE : Nontrivial E
  · exact lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial μ hn hζ h0
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hpos : 0 < ENNReal.ofReal (ζ 0 ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero h0)
    have heq : ∀ x : E, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) = ∞ := by
      intro x
      rw [Subsingleton.elim x 0]
      simp [hpos.ne']
    simpa only [heq, lintegral_const] using
      ENNReal.top_mul (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))

end TauCeti
