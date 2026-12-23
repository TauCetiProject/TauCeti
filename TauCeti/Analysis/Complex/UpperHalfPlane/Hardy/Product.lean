/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.MeasureTheory.Integral.CauchyKernelLimit

/-!
# The product law for `H²` of the upper half-plane

If `F, G ∈ H²(ℂ₊)` have boundary functions `f`, `g`, then `∫ f(x) g(x) dx = 0`
(`TauCeti.MemUpperHalfPlaneHardy.integral_mul_eq_zero`). Equivalently, the boundary functions of
`H²(ℂ₊)` are orthogonal in `L²(ℝ)` to the complex conjugates of such functions, which are the
boundary functions of `H²(ℂ₋)`.

If `G` is bounded, then `H = G F ∈ H²(ℂ₊)` has boundary function `h = f g ∈ L¹(ℝ)`, and the Cauchy
formula gives `∫ h(x) / (x + it) dx = 0` for `t > 0`. Multiplying by `it` and letting `t → ∞`
gives `∫ h = 0`
(`MeasureTheory.Integrable.integral_eq_zero_of_eventually_integral_div_ofReal_add_mul_I_eq_zero`).
In general this applies to the translates `G(· + is)`, whose restrictions to `ℝ` tend to `g` in
`L²(ℝ)` as `s → 0⁺`.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

namespace MemUpperHalfPlaneHardy

variable {F G : ℂ → ℂ} {f g : ℝ → ℂ}

/-- The product law when the second factor is a vertical translate `G(· + is)`, `s > 0`. -/
private theorem integral_mul_slice_eq_zero (hF : MemUpperHalfPlaneHardy 2 F)
    (hG : MemUpperHalfPlaneHardy 2 G)
    (hf : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, f x * G (x + s * I) = 0 := by
  set N := (upperHalfPlaneHardyNorm 2 G).toReal
  have him (w : ℂ) : (w + s * I).im = w.im + s := by simp
  have hmem {w : ℂ} (hw : 0 ≤ w.im) : w + s * I ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet] using add_pos_of_nonneg_of_pos hw hs
  -- the translate is holomorphic and bounded
  have hGd : DifferentiableOn ℂ (fun w ↦ G (w + s * I)) upperHalfPlaneSet :=
    hG.differentiableOn.comp (differentiableOn_id.add_const _) fun w hw ↦ hmem (le_of_lt hw)
  have hGb : ∀ w ∈ upperHalfPlaneSet, ‖G (w + s * I)‖ ≤ (√(N ^ 2 / (4 * π * s))).toNNReal := by
    intro w hw
    have hw' : 0 < w.im := hw
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    refine Real.le_sqrt_of_sq_le ((hG.norm_sq_le (z := w + s * I) (hmem hw'.le)).trans ?_)
    rw [him]
    gcongr
    linarith
  have hH := hF.bdd_mul hGd hGb
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ ((fun w ↦ G (w + s * I)) * F) (x + y * I)) (𝓝[>] 0)
      (𝓝 (f x * G (x + s * I))) := by
    filter_upwards [hf] with x hx
    have hc : ContinuousAt G (x + s * I) := (hG.differentiableOn.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hmem (by simp)))).continuousAt
    have ht : Tendsto (fun y : ℝ ↦ (x : ℂ) + y * I + s * I) (𝓝[>] 0) (𝓝 (x + s * I)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    rw [mul_comm (f x)]
    exact (hc.tendsto.comp ht).mul hx
  have hint : Integrable fun x : ℝ ↦ f x * G (x + s * I) :=
    (hF.memLp_of_ae_tendsto_slice two_ne_zero hf).integrable_mul (hG.memLp_slice two_ne_zero hs)
  refine hint.integral_eq_zero_of_eventually_integral_div_ofReal_add_mul_I_eq_zero ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := hH.integral_div_ofReal_sub_conj_eq_zero hlim (z := t * I)
    (by simpa only [mul_I_im, ofReal_re] using ht)
  simpa only [map_mul, conj_ofReal, conj_I, mul_neg, sub_neg_eq_add] using h

/-- **The product law for `H²(ℂ₊)`**: if `F, G ∈ H²(ℂ₊)` have boundary functions `f`, `g`, then
`∫ f(x) g(x) dx = 0`. -/
theorem integral_mul_eq_zero (hF : MemUpperHalfPlaneHardy 2 F) (hG : MemUpperHalfPlaneHardy 2 G)
    (hf : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hg : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ G (x + y * I)) (𝓝[>] 0) (𝓝 (g x))) :
    ∫ x, f x * g x = 0 := by
  have hf2 := hF.memLp_of_ae_tendsto_slice two_ne_zero hf
  have hg2 := hG.memLp_of_ae_tendsto_slice two_ne_zero hg
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x : ℝ, f x * G (x + s * I)) (𝓝[>] 0)
      (𝓝 (∫ x, f x * g x)) := by
    refine tendsto_integral_of_L1' _ (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
      hf2.integrable_mul (hG.memLp_slice two_ne_zero hs)) ?_
    have h := ENNReal.Tendsto.const_mul (a := eLpNorm f 2 volume)
      (hG.tendsto_eLpNorm_sub_of_ae_tendsto_slice ENNReal.one_lt_two ENNReal.ofNat_ne_top hg)
      (.inr hf2.eLpNorm_lt_top.ne)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ zero_le) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
    refine le_trans (le_of_eq ?_) (eLpNorm_smul_le_mul_eLpNorm (r := 1) hf2.aestronglyMeasurable
      ((hG.memLp_slice two_ne_zero hs).sub hg2).aestronglyMeasurable)
    exact congrArg (eLpNorm · 1 volume) (funext fun x ↦ by simp [mul_sub])
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  exact eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
    (hF.integral_mul_slice_eq_zero hG hf hs).symm

end MemUpperHalfPlaneHardy

end TauCeti
