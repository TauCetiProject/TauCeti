/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
public import TauCeti.Analysis.MellinTransform.WeightedPlancherel
import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Mellin transform of the Weyl integral

The Weyl integral `I^α_- f(x) = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy` of complex order `α`
(`TauCeti.weylIntegral`) is a multiplicative convolution on `(0, ∞)`:

`I^α_- f(x) = ∫_0^∞ k(x / y) y^α f(y) dy / y`, where `k(u) = Γ(α)⁻¹ (1 - u)^(α - 1)` for `0 < u < 1`
and `k(u) = 0` for `u > 1`.

So the Mellin transform turns it into a shift by `α` followed by multiplication with the Mellin
transform of `k`, a beta integral:

`𝓜(I^α_- f)(s) = Γ(s) / Γ(s + α) · 𝓜f(s + α)`.

The multiplier has no zeros in `Re s > 0`, so uniqueness of Mellin transforms on a vertical line
makes `I^α_-` injective on functions with an absolutely convergent Mellin transform. The same
convolution structure bounds `I^α_-` between weighted `Lᵖ` spaces: the kernel, with the two weights
moved into it, is homogeneous of degree `-1`.

## Main results

* `TauCeti.hasMellin_weylIntegral`: for `Re α > 0`, `Re s > 0` and `f` Mellin convergent at `s + α`,
  the function `I^α_- f` is Mellin convergent at `s`, with transform
  `Γ(s) / Γ(s + α) · 𝓜f(s + α)`.
* `TauCeti.weylIntegral_ae_eq_iff`: two functions that are Mellin convergent at `s + α` have Weyl
  integrals that agree almost everywhere on `(0, ∞)` exactly when they agree almost everywhere
  there.
* `TauCeti.eLpNorm_rpow_smul_weylIntegral_le`: for `c > 0` and `1 ≤ p < ∞`,
  `‖x^(c - 1/p) I^α_- f‖_p ≤ Β(c, Re α) / |Γ(α)| ‖x^(c + Re α - 1/p) f‖_p` on `(0, ∞)`.
* `TauCeti.eLpNorm_weylIntegral_mellinL2Measure_le`,
  `TauCeti.memLp_weylIntegral_mellinL2Measure`: the case `p = 2`, on the spaces
  `L²(x^(2c - 1) dx)` on which the Mellin transform is unitary up to a constant.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (4-2-24)–(4-2-25), p. 271.
* L. Debnath and D. Bhatta, *Integral transforms and their applications*, 3rd ed., CRC Press,
  2014, (8.5.13), p. 383.
-/

public section

open MeasureTheory Set Filter Complex
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℂ}

/-! ### The Mellin multiplier -/

/-- For `x > 0`, the integral `∫_x^∞ (y - x)^(α - 1) f(y) dy` is the multiplicative convolution of
`y^α f(y)` with `(1 - u)^(α - 1)` on `(0, 1]`. -/
private theorem integral_inv_smul_indicator_smul_cpow_smul (α : ℂ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x) :
    ∫ y in Ioi (0 : ℝ), y⁻¹ • ((Ioc 0 1).indicator (fun t : ℝ ↦ (1 - (t : ℂ)) ^ (α - 1)) (x / y) •
      (y : ℂ) ^ α • f y) = ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  rw [← integral_Ici_eq_integral_Ioi (x := x), ← inter_eq_left.2 (Ici_subset_Ioi.2 hx), inter_comm,
    ← setIntegral_indicator measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  by_cases hxy : x ≤ y
  · have hmem : x / y ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx hy, (div_le_one hy).2 hxy⟩
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have hsub : ((y - x : ℝ) : ℂ) = (y : ℂ) * ((1 - x / y : ℝ) : ℂ) := by
      push_cast
      field_simp
    simp only [indicator_of_mem hmem, indicator_of_mem (mem_Ici.2 hxy)]
    rw [hsub, ofReal_mul_cpow hy.le, ← coe_smul, smul_smul, smul_smul, cpow_sub _ _ hy0, cpow_one]
    congr 1
    push_cast
    field_simp
  · have hmem : x / y ∉ Ioc (0 : ℝ) 1 := fun h ↦ hxy ((div_le_one hy).1 h.2)
    simp only [indicator_of_notMem hmem, indicator_of_notMem (mt mem_Ici.1 hxy), zero_smul,
      smul_zero]

/-- **The Mellin transform of the Weyl integral.** For `Re α > 0`, `Re s > 0` and `f` Mellin
convergent at `s + α`, the Weyl integral `I^α_- f` is Mellin convergent at `s`, and
`𝓜(I^α_- f)(s) = Γ(s) / Γ(s + α) · 𝓜f(s + α)`. -/
theorem hasMellin_weylIntegral {s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {f : ℝ → E}
    (hf : MellinConvergent f (s + α)) :
    HasMellin (weylIntegral α f) s ((Gamma s / Gamma (s + α)) • mellin f (s + α)) := by
  by_cases hE : CompleteSpace E
  swap
  · -- in an incomplete space every integral is `0`
    have hzero : weylIntegral α f = fun _ ↦ 0 := by
      ext x
      rw [weylIntegral_def, integral_of_not_completeSpace hE, smul_zero]
    simp only [HasMellin, hzero, MellinConvergent, mellin, smul_zero,
      integral_of_not_completeSpace hE, integrableOn_zero, and_self]
  have hF : MellinConvergent (fun y : ℝ ↦ (y : ℂ) ^ α • f y) s := MellinConvergent.cpow_smul.2 hf
  -- the Mellin transform of the kernel is the beta integral `Β(s, α)`
  have hk : HasMellin ((Ioc 0 1).indicator fun t : ℝ ↦ (1 - (t : ℂ)) ^ (α - 1)) s
      (betaIntegral s α) := by
    simpa using hasMellin_cpow_mul_one_sub_cpow_Ioc (a := 0) (b := α - 1) (s := s)
      (by simpa using hs) (by simpa using hα)
  have h := hasMellin_integral_inv_smul_bilinear (ContinuousLinearMap.lsmul ℂ ℂ).flip hF hk.1
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, hk.2,
    mellin_cpow_smul] at h
  have hB : betaIntegral s α = Gamma s * Gamma α / Gamma (s + α) := by
    rw [Gamma_mul_Gamma_eq_betaIntegral hs hα, mul_div_cancel_left₀ _
      (Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos hs hα))]
  refine (hasMellin_congr fun x (hx : 0 < x) ↦ ?_).2
    ⟨h.1.const_smul (Gamma α)⁻¹, (mellin_const_smul _ _ _).trans ?_⟩
  · rw [weylIntegral_eq_integral_Ioi, integral_inv_smul_indicator_smul_cpow_smul α f hx]
  · rw [h.2, smul_smul, hB]
    congr 1
    field_simp [Gamma_ne_zero_of_re_pos hα]

/-- **Injectivity of the Weyl integral.** For `Re α > 0`, `Re s > 0` and `f`, `g` Mellin convergent
at `s + α`, the Weyl integrals of `f` and `g` agree almost everywhere on `(0, ∞)` if and only if
`f` and `g` do. -/
theorem weylIntegral_ae_eq_iff [CompleteSpace E] {s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re)
    {f g : ℝ → E} (hf : MellinConvergent f (s + α)) (hg : MellinConvergent g (s + α)) :
    weylIntegral α f =ᵐ[volume.restrict (Ioi 0)] weylIntegral α g ↔
      f =ᵐ[volume.restrict (Ioi 0)] g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine MellinConvergent.ae_eq_of_mellin_eq_on_verticalLine (c := (s + α).re)
      (hf.of_re_eq (ofReal_re _)) (hg.of_re_eq (ofReal_re _)) fun z (hz : z.re = _) ↦ ?_
    have hw : 0 < (z - α).re := by rwa [sub_re, hz, add_re, add_sub_cancel_right]
    have hΓ : Gamma (z - α) / Gamma z ≠ 0 :=
      div_ne_zero (Gamma_ne_zero_of_re_pos hw)
        (Gamma_ne_zero_of_re_pos (by rw [hz, add_re]; exact add_pos hs hα))
    have key := (hasMellin_weylIntegral hα hw
      (by rw [sub_add_cancel]; exact hf.of_re_eq hz)).2.symm.trans <|
      ((hasMellin_congr_ae h).2 (hasMellin_weylIntegral hα hw
        (by rw [sub_add_cancel]; exact hg.of_re_eq hz))).2
    rw [sub_add_cancel] at key
    exact smul_right_injective E hΓ key
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact weylIntegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx.le) h) α

/-! ### Weighted `Lᵖ` bounds -/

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
Equivalently, `‖x^c I^α_- f‖ ≤ Β(c, Re α) / |Γ(α)| ‖x^(c + Re α) f‖` in `Lᵖ((0, ∞), dx / x)`. -/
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

/-- For `Re α > 0` and `c > 0`, the Weyl integral of order `α` maps `L²(x^(2(c + Re α) - 1) dx)` to
`L²(x^(2c - 1) dx)` on `(0, ∞)`, with norm at most `Β(c, Re α) / |Γ(α)|`. -/
theorem eLpNorm_weylIntegral_mellinL2Measure_le (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    eLpNorm (weylIntegral α f) 2 (mellinL2Measure c) ≤
      ENNReal.ofReal (ProbabilityTheory.beta c α.re / ‖Gamma α‖) *
        eLpNorm f 2 (mellinL2Measure (c + α.re)) := by
  simpa only [eLpNorm_mellinL2Measure, ENNReal.toReal_ofNat, one_div] using
    eLpNorm_rpow_smul_weylIntegral_le hα hc one_le_two ENNReal.ofNat_ne_top f

/-- For `Re α > 0` and `c > 0`, if `f` is square integrable for `x^(2(c + Re α) - 1) dx` on
`(0, ∞)`, then its Weyl integral of order `α` is square integrable for `x^(2c - 1) dx`. -/
theorem memLp_weylIntegral_mellinL2Measure (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) {f : ℝ → E}
    (hf : MemLp f 2 (mellinL2Measure (c + α.re))) :
    MemLp (weylIntegral α f) 2 (mellinL2Measure c) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero] at hf ⊢
  exact (eLpNorm_weylIntegral_mellinL2Measure_le hα hc f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

end TauCeti
