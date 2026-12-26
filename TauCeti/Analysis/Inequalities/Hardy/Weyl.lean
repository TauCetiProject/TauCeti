/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# A weighted Hardy inequality for the Weyl integral

The Weyl integral `I^α_- f(x) = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy` of complex order `α`
(`TauCeti.weylIntegral`) is bounded between `Lᵖ` spaces on `(0, ∞)` with power weights. It is the
counterpart of the inequality for Riemann–Liouville integrals in
`TauCeti.Analysis.Inequalities.Hardy.RiemannLiouville`.

## Main results

* `TauCeti.eLpNorm_rpow_smul_weylIntegral_le`: for `Re α > 0`, `c > 0` and `1 ≤ p < ∞`,
  `‖x^(c - 1/p) I^α_- f‖_p ≤ Β(c, Re α) / |Γ(α)| ‖x^(c + Re α - 1/p) f‖_p` on `(0, ∞)`.

## Method

With the two weights moved into it, the kernel `|Γ(α)|⁻¹ (y - x)^(Re α - 1) 1_{x < y}` that
dominates the Weyl integral is homogeneous of degree `-1`, and its constant is the beta integral
`|Γ(α)|⁻¹ ∫_1^∞ (y - 1)^(Re α - 1) y^(-(Re α + c)) dy = Β(c, Re α) / |Γ(α)|`. The bound is then the
operator inequality for homogeneous kernels, `TauCeti.lintegral_rpow_lintegral_kernel_le`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 319 (b), pp. 229–230.
-/

public section

open MeasureTheory Set Complex
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℂ}

/-- The kernel `K(y, x) = 1_{x < y} G x^(c - q) y^(q - c - a) (y - x)^(a - 1)`. For `a = Re α`,
`q = 1/p` and `G = |Γ(α)|⁻¹` it dominates the Weyl integral with the weights `x^(c - 1/p)` on the
output and `y^(c + Re α - 1/p)` on the input. -/
private noncomputable def weightedWeylKernel (a c q G y x : ℝ) : ℝ≥0∞ :=
  if x < y then ENNReal.ofReal (G * (x ^ (c - q) * y ^ (q - c - a) * (y - x) ^ (a - 1))) else 0

private theorem measurable_uncurry_weightedWeylKernel (a c q G : ℝ) :
    Measurable (Function.uncurry (weightedWeylKernel a c q G)) := by
  simp only [Function.uncurry_def, weightedWeylKernel]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
    measurable_const

/-- The kernel is homogeneous of degree `-1`. -/
private theorem weightedWeylKernel_mul_mul (a c q G : ℝ) {r y x : ℝ} (hr : 0 < r) (hy : 0 < y)
    (hx : 0 < x) :
    weightedWeylKernel a c q G (r * y) (r * x) =
      (ENNReal.ofReal r)⁻¹ * weightedWeylKernel a c q G y x := by
  simp only [weightedWeylKernel, mul_lt_mul_iff_right₀ hr]
  split_ifs with h
  · have hpow : r ^ (c - q) * r ^ (q - c - a) * r ^ (a - 1) = r⁻¹ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_neg_one]
      ring_nf
    rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← mul_sub,
      Real.mul_rpow hr.le hx.le, Real.mul_rpow hr.le hy.le, Real.mul_rpow hr.le (sub_nonneg.2 h.le),
      ← hpow]
    ring_nf
  · rw [mul_zero]

/-- The constant of the kernel is `G ∫_1^∞ (y - 1)^(a - 1) y^(-(a + c)) dy = G Β(c, a)`. -/
private theorem kernelConstant_weightedWeylKernel {a c p G : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hG : 0 ≤ G) :
    kernelConstant (weightedWeylKernel a c p⁻¹ G) p =
      ENNReal.ofReal (G * ProbabilityTheory.beta c a) := by
  have hint := integrableOn_rpow_mul_one_add_rpow ha hc
  -- translate the beta integral over `(0, ∞)` to `(1, ∞)`
  have hsub := integral_comp_add_right_Ioi
    (fun x : ℝ ↦ (x - 1) ^ (a - 1) * x ^ (-(a + c))) 0 1
  have hsubi := integrableOn_Ioi_comp_add_right_iff
    (f := fun x : ℝ ↦ (x - 1) ^ (a - 1) * x ^ (-(a + c))) (a := 0) (c := 1)
  simp only [add_sub_cancel_right, zero_add] at hsub hsubi
  simp only [add_comm _ (1 : ℝ)] at hsub hsubi
  rw [integral_rpow_mul_one_add_rpow ha hc, ProbabilityTheory.beta_comm] at hsub
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 1)]
      fun x : ℝ ↦ G * ((x - 1) ^ (a - 1) * x ^ (-(a + c))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have := sub_pos.2 hx
    positivity
  rw [hsub, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((hsubi.1 hint).const_mul G) hnn, kernelConstant_def,
    ← inter_eq_left.2 (Ioi_subset_Ioi (zero_le_one' ℝ)), ← setLIntegral_indicator measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  by_cases h : 1 < x
  · simp only [weightedWeylKernel, ite_eq_left h, indicator_of_mem (mem_Ioi.2 h), Real.one_rpow,
      one_mul]
    rw [← ENNReal.ofReal_mul (by have := sub_pos.2 h; positivity)]
    congr 1
    rw [show -(a + c) = (p⁻¹ - c - a) + -p⁻¹ by ring, Real.rpow_add hx]
    ring
  · simp only [weightedWeylKernel, ite_eq_right h, indicator_of_notMem (mt mem_Ioi.1 h), zero_mul]

/-- The weighted Weyl integral is dominated by the operator with kernel `weightedWeylKernel`. -/
private theorem enorm_rpow_smul_weylIntegral_le (α : ℂ) (c q : ℝ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x) :
    ‖x ^ (c - q) • weylIntegral α f x‖ₑ ≤
      ∫⁻ y in Ioi 0, weightedWeylKernel α.re c q ‖Gamma α‖⁻¹ y x *
        ‖y ^ (c + α.re - q) • f y‖ₑ := by
  rw [weylIntegral_eq_integral_Ioi, ← integral_smul, ← integral_smul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  rw [← inter_eq_left.2 (Ioi_subset_Ioi hx.le), ← setLIntegral_indicator measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  by_cases h : x < y
  · have hxy : 0 < y - x := sub_pos.2 h
    have hpow : y ^ (q - c - α.re) * y ^ (c + α.re - q) = 1 := by
      rw [← Real.rpow_add hy, show q - c - α.re + (c + α.re - q) = 0 by ring, Real.rpow_zero]
    simp only [weightedWeylKernel, ite_eq_left h, indicator_of_mem (mem_Ioi.2 h)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [norm_smul, norm_inv, norm_cpow_eq_rpow_re_of_pos hxy, sub_re, one_re,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    linear_combination (-(x ^ (c - q) * ‖Gamma α‖⁻¹ * (y - x) ^ (α.re - 1) * ‖f y‖)) * hpow
  · simp only [weightedWeylKernel, ite_eq_right h, indicator_of_notMem (mt mem_Ioi.1 h), zero_mul]

/-- **Weighted `Lᵖ` bound for the Weyl integral.** For `Re α > 0`, `c > 0` and `1 ≤ p < ∞`, on
`(0, ∞)`,
`‖x^(c - 1/p) I^α_- f‖_p ≤ Β(c, Re α) / |Γ(α)| ‖x^(c + Re α - 1/p) f‖_p`.
Equivalently, `‖x^c I^α_- f‖ ≤ Β(c, Re α) / |Γ(α)| ‖x^(c + Re α) f‖` in `Lᵖ((0, ∞), dx / x)`.
This is the operator inequality for homogeneous kernels
`TauCeti.lintegral_rpow_lintegral_kernel_le` (Hardy–Littlewood–Pólya, Theorem 319 (b)). -/
theorem eLpNorm_rpow_smul_weylIntegral_le (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (f : ℝ → E) :
    eLpNorm (fun x : ℝ ↦ x ^ (c - p.toReal⁻¹) • weylIntegral α f x) p (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (ProbabilityTheory.beta c α.re / ‖Gamma α‖) *
        eLpNorm (fun y : ℝ ↦ y ^ (c + α.re - p.toReal⁻¹) • f y) p (volume.restrict (Ioi 0)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hpos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hC : 0 < ProbabilityTheory.beta c α.re / ‖Gamma α‖ :=
    div_pos (ProbabilityTheory.beta_pos hc hα) (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hα))
  by_cases hg : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (c + α.re - p.toReal⁻¹) • f y)
      (volume.restrict (Ioi 0))
  swap
  · -- the right-hand side is `∞`
    rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    refine (AEStronglyMeasurable.smul (f := fun y : ℝ ↦ y ^ (-(c + α.re - p.toReal⁻¹)))
      (by fun_prop) hg).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    simp only [Pi.smul_apply', smul_smul, ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero,
      one_smul]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (c - p.toReal⁻¹) • weylIntegral α f x)
      (volume.restrict (Ioi 0)) :=
    AEStronglyMeasurable.smul (f := fun x : ℝ ↦ x ^ (c - p.toReal⁻¹)) (by fun_prop)
      (aestronglyMeasurable_weylIntegral α hf)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg]
  refine (ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioi fun x hx ↦
    ENNReal.rpow_le_rpow (enorm_rpow_smul_weylIntegral_le α c p.toReal⁻¹ f hx) hpos.le).trans
    (lintegral_rpow_lintegral_kernel_le
      (measurable_uncurry_weightedWeylKernel α.re c p.toReal⁻¹ ‖Gamma α‖⁻¹)
      (fun _ _ _ hr hy hx ↦ weightedWeylKernel_mul_mul _ _ _ _ hr hy hx) hp1 hg.eNorm))
    (by positivity)).trans_eq ?_
  rw [kernelConstant_weightedWeylKernel hα hc (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpos.ne', ENNReal.rpow_one, div_eq_inv_mul (ProbabilityTheory.beta _ _)]

end TauCeti
