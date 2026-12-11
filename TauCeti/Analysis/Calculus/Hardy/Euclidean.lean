/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Calculus.Hardy.Radial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Hardy's inequality in a Euclidean space

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure. For a
compactly supported `C¹` function `ζ` on `E` and `n ≥ 3`,

`((n - 2) / 2)² ∫ |x|⁻² ζ(x)² dx ≤ ∫ |Dζ(x)|² dx`,

with the left side read as an extended integral. In polar coordinates `x = rω` this is the
weighted radial Hardy inequality on each ray. In dimension at most two the weighted integral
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem radial_integral_inv_enorm_sq {ω : E} (hω : ‖ω‖ = 1) {n : ℕ} (hn : 3 ≤ n)
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * (‖r • ω‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (f r ^ 2)) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (n - 3) * f r ^ 2) := by
  have hA : Integrable (fun r ↦ r ^ (n - 3) * f r ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)).mul_left
  rw [ofReal_integral_eq_lintegral_ofReal hA.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
      have : (0 : ℝ) < r := mem_Ioi.mp hr
      positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrω : ‖r • ω‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm, norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
  have hpow : r ^ (n - 1) = r ^ (n - 3) * r ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hrω]
  have hcancel : r ^ (n - 1) * (r⁻¹ ^ 2 * f r ^ 2) = r ^ (n - 3) * f r ^ 2 := by
    rw [hpow]
    field_simp
  simpa only [ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
    ENNReal.ofReal_inv_of_pos hr] using
    congrArg ENNReal.ofReal hcancel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem hardy_ray {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    {ω : E} (hω : ‖ω‖ = 1) {n : ℕ} (hn : 3 ≤ n) :
    ENNReal.ofReal ((((n : ℝ) - 2) / 2) ^ 2) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * (‖r • ω‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ (r • ω) ^ 2)) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (‖fderiv ℝ ζ (r • ω)‖ ^ 2) := by
  set f : ℝ → ℝ := fun r ↦ ζ (r • ω) with hf_def
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hf : ContDiff ℝ 1 f := hζ.comp (contDiff_id.smul contDiff_const)
  have hfc : HasCompactSupport f := hc.comp_isClosedEmbedding (isClosedEmbedding_smul_left hω0)
  have hderiv (r : ℝ) : deriv f r = fderiv ℝ ζ (r • ω) ω := by
    simpa only [zero_add] using
      (hζ.differentiable one_ne_zero (0 + r • ω)).deriv_comp_add_smul
  have hD : Integrable (fun r ↦ r ^ (n - 1) * deriv f r ^ 2) := by
    have hd : Continuous (fun r ↦ r ^ (n - 1) * deriv f r ^ 2) :=
      (continuous_id.pow (n - 1)).mul ((hf.continuous_deriv le_rfl).pow 2)
    exact hd.integrable_of_hasCompactSupport
      (hfc.deriv.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)).mul_left
  have hR : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * deriv f r ^ 2) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (‖fderiv ℝ ζ (r • ω)‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        have : (0 : ℝ) < r := mem_Ioi.mp hr
        positivity)]
    refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hderiv]
    have hbound := (fderiv ℝ ζ (r • ω)).le_opNorm ω
    rw [hω, mul_one] at hbound
    exact sq_le_sq.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound)
  rw [radial_integral_inv_enorm_sq hω hn hf.continuous hfc,
    ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (radialHardy hf hfc hn)).trans hR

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
  have hζm : Measurable ζ := hζ.continuous.measurable
  have hgm : Measurable fun x ↦ ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) :=
    ((hζ.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := μ) (by fun_prop),
    lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := μ) hgm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω ↦ hardy_ray hζ hc (norm_eq_of_mem_sphere ω) hn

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
