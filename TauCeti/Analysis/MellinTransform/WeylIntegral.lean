/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
public import TauCeti.Analysis.MellinTransform.WeightedPlancherel
import TauCeti.Analysis.Inequalities.Hardy.Weyl
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.MellinTransform.Uniqueness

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
makes `I^α_-`, for `Re α > 0`, injective on functions that are Mellin convergent at a common point
`s + α` with `Re s > 0`. The weighted `Lᵖ` bound `TauCeti.eLpNorm_rpow_smul_weylIntegral_le`, taken
at `p = 2`, bounds `I^α_-` between the spaces `L²(x^(2c - 1) dx)`, on which the Mellin transform is
unitary up to a constant.

## Main results

* `TauCeti.hasMellin_weylIntegral`: for `Re α > 0`, `Re s > 0` and `f` Mellin convergent at `s + α`,
  the function `I^α_- f` is Mellin convergent at `s`, with transform
  `Γ(s) / Γ(s + α) · 𝓜f(s + α)`.
* `TauCeti.weylIntegral_ae_eq_iff`: for `Re α > 0`, `Re s > 0` and two functions that are Mellin
  convergent at `s + α`, their Weyl integrals agree almost everywhere on `(0, ∞)` exactly when the
  functions do.
* `TauCeti.eLpNorm_weylIntegral_mellinL2Measure_le`,
  `TauCeti.memLp_weylIntegral_mellinL2Measure`: for `Re α > 0` and `c > 0`, the Weyl integral maps
  `L²(x^(2(c + Re α) - 1) dx)` to `L²(x^(2c - 1) dx)`, with norm at most `Β(c, Re α) / |Γ(α)|`.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (4-2-24)–(4-2-25), p. 271.
* L. Debnath and D. Bhatta, *Integral transforms and their applications*, 3rd ed., CRC Press,
  2014, (8.5.13), p. 383.
-/

public section

open MeasureTheory Set Filter Complex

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

/-! ### The spaces `L²(x^(2c - 1) dx)` -/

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
