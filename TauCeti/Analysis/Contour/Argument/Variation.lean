/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Integrand
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.SegmentSum
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log

/-!
# The variation of a continuous argument along a curve

A curve `c : ℝ → ℂ`, continuous and nowhere zero on `[a, b]`, has a *continuous argument*: a
function `θ`, continuous on `[a, b]`, with `c t = ‖c t‖ · exp (i θ t)` there
(`TauCeti.Contour.exists_continuousOn_eq_norm_mul_exp`). Two such arguments differ by a constant
multiple of `2π`, so the *variation* `θ b - θ a` does not depend on the choice
(`TauCeti.Contour.sub_eq_sub_of_eq_norm_mul_exp`); both facts are proved in
`TauCeti.Analysis.Contour.Argument.Lift`.

The variation is the imaginary part of the logarithmic integral: if `c` is absolutely continuous,

`∫_a^b c' / c = (log ‖c b‖ - log ‖c a‖) + i (θ b - θ a)`

(`AbsolutelyContinuousOnInterval.integral_deriv_div_eq_log_norm_add_I_mul_sub`), with no condition
on how `θ` was built. Applied to `c = h ∘ γ` for `h` analytic and zero-free along an absolutely
continuous curve `γ`, the left side is the contour integral of the logarithmic derivative `h' / h`
along `γ` (`AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_log_norm_add_I_mul_sub`).
For a closed curve the modulus term vanishes, and the winding number about `w` is the variation of
a continuous argument of `γ - w` divided by `2π`
(`AbsolutelyContinuousOnInterval.windingNumber_eq_sub_div_two_pi`). These identities hold for
either order of the endpoints, with the hypotheses stated on `[[a, b]] = uIcc a b`.

Taking imaginary parts, the variation of a continuous argument of `c` is the angular integral
`∫_a^b Im (c' / c)` (`AbsolutelyContinuousOnInterval.integral_realWindingIntegrand_eq_sub`). A
continuous argument `θ` of a second function `W`, of which nothing but `θ` is assumed continuous,
is compared with the arc `z` as long as the ratio `W / z` stays in the slit plane: then `θ` varies
by the angular integral of `z` plus the change of the principal argument of `W / z`
(`AbsolutelyContinuousOnInterval.sub_eq_integral_realWindingIntegrand_add_arg_div_sub_arg_div`).
At a corner where the direction of an arc jumps from `a` to `b`, the principal argument of `w / v`
drops by exactly `arg (b / a)` when `v` turns from `a` to `b` through the angle `arg (b / a)` with
`w / v` staying in the slit plane (`Complex.arg_div_sub_arg_div_eq_arg_div`); no multiple of `2π`
appears. With `z` the velocity of a piecewise regular planar curve, these describe the
tangent-angle lift of the curve along its arcs and across its corners.

These are the forms in which the argument principle is used to count zeros by following the
argument of a function along a contour, as in the classical proof of the Riemann–von Mangoldt
formula, where only the difference of the argument at two points of a path enters.

## References

* L. Ahlfors, *Complex Analysis*, Chapter 4, §5.2.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §9.3.
-/

public section

open Complex MeasureTheory Set TauCeti.Contour

open scoped Real Interval

namespace AbsolutelyContinuousOnInterval

variable {c : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}

/-- **The logarithmic integral is the change of the logarithm of the modulus plus `i` times the
variation of a continuous argument.** For `c` absolutely continuous and nowhere zero on
`[[a, b]]`, and any continuous argument `θ` of `c` on `[[a, b]]`,

`∫_a^b c' / c = (log ‖c b‖ - log ‖c a‖) + i (θ b - θ a)`. -/
theorem integral_deriv_div_eq_log_norm_add_I_mul_sub (hc : AbsolutelyContinuousOnInterval c a b)
    (hne : ∀ t ∈ uIcc a b, c t ≠ 0) (hθ : ContinuousOn θ (uIcc a b))
    (hlift : ∀ t ∈ uIcc a b, c t = ‖c t‖ * exp (I * θ t)) :
    ∫ t in a..b, deriv c t / c t = (Real.log ‖c b‖ - Real.log ‖c a‖ : ℝ) + I * (θ b - θ a : ℝ) := by
  -- Both sides change sign when `a` and `b` are swapped, so it suffices to treat `a ≤ b`.
  wlog hab : a ≤ b generalizing a b
  · have h := this hc.symm (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (by rwa [uIcc_comm])
      (not_le.mp hab).le
    rw [intervalIntegral.integral_symm, h]
    push_cast
    ring
  have hcont : ContinuousOn c (Icc a b) := uIcc_of_le hab ▸ hc.continuousOn
  rw [uIcc_of_le hab] at hne hθ hlift
  -- Compare with the argument assembled along a partition, whose variation is a segment sum.
  obtain ⟨N, s, -, hs0, hsN, hsmono, -, hsne, hslit, hθ₀, hlift₀⟩ :=
    exists_continuousOn_arg_lift_with_partition (w := 0) hab hcont hne
  simp only [sub_zero] at hslit hsne hθ₀ hlift₀
  have hsum := hc.integral_inv_sub_mul_deriv_eq_log_norm_add_I_mul_sum_log_im (w := 0) hs0 hsN
    hsmono (by simpa only [sub_zero] using hslit)
  simp only [sub_zero, inv_mul_eq_div] at hsum
  rw [hsum, sub_eq_sub_of_eq_norm_mul_exp isPreconnected_Icc (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hne hθ hθ₀ hlift hlift₀,
    sum_im_log_segRatio_eq_sum_of_le hsmono hsN.le,
    sum_im_log_segRatio_eq_zero_of_le hsmono (fun j hj ↦ by simpa using hsne j hj.le) hs0.ge]
  simp

/-- **The contour integral of a logarithmic derivative in terms of a continuous argument.** If `h`
is analytic and zero-free along an absolutely continuous curve `γ` on `[[a, b]]`, and `θ` is a
continuous argument of `h ∘ γ` there, then

`∫_a^b γ' · (h' / h) ∘ γ = (log ‖h (γ b)‖ - log ‖h (γ a)‖) + i (θ b - θ a)`. -/
theorem integral_deriv_smul_logDeriv_eq_log_norm_add_I_mul_sub {γ : ℝ → ℂ} {h : ℂ → ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hh : ∀ t ∈ uIcc a b, AnalyticAt ℂ h (γ t))
    (hne : ∀ t ∈ uIcc a b, h (γ t) ≠ 0) (hθ : ContinuousOn θ (uIcc a b))
    (hlift : ∀ t ∈ uIcc a b, h (γ t) = ‖h (γ t)‖ * exp (I * θ t)) :
    ∫ t in a..b, deriv γ t • logDeriv h (γ t) =
      (Real.log ‖h (γ b)‖ - Real.log ‖h (γ a)‖ : ℝ) + I * (θ b - θ a : ℝ) := by
  -- `h ∘ γ` is absolutely continuous and misses `0`, and its winding number about `0` is computed
  -- by both integrals.
  have hhγ : AbsolutelyContinuousOnInterval (h ∘ γ) a b := by
    refine hγ.comp_of_contDiffAt ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ((hh t ht).contDiffAt (n := 1)).restrict_scalars ℝ
  have key := (hγ.windingNumber_comp_eq_integral_logDeriv hh hne).symm.trans
    (hhγ.windingNumber_eq_integral fun ⟨t, ht, e⟩ ↦ hne t ht e)
  rw [mul_right_inj' (inv_ne_zero two_pi_I_ne_zero)] at key
  rw [key]
  simpa only [Function.comp_apply, sub_zero, inv_mul_eq_div] using
    hhγ.integral_deriv_div_eq_log_norm_add_I_mul_sub hne hθ hlift

/-- **The winding number is the variation of a continuous argument divided by `2π`.** For a
closed absolutely continuous curve `γ` on `[[a, b]]` avoiding `w`, and any continuous argument `θ`
of `γ - w` on `[[a, b]]`, the winding number of `γ` about `w` is `(θ b - θ a) / (2π)`. -/
theorem windingNumber_eq_sub_div_two_pi {γ : ℝ → ℂ} {w : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hne : ∀ t ∈ uIcc a b, γ t ≠ w) (hθ : ContinuousOn θ (uIcc a b))
    (hlift : ∀ t ∈ uIcc a b, γ t - w = ‖γ t - w‖ * exp (I * θ t)) :
    windingNumber γ a b w = ((θ b - θ a) / (2 * π) : ℝ) := by
  have hc : AbsolutelyContinuousOnInterval (fun t ↦ γ t - w) a b :=
    hγ.sub (LipschitzWith.const w).lipschitzOnWith.absolutelyContinuousOnInterval
  have h := hc.integral_deriv_div_eq_log_norm_add_I_mul_sub
    (fun t ht ↦ sub_ne_zero.mpr (hne t ht)) hθ hlift
  simp only [deriv_sub_const] at h
  rw [hγ.windingNumber_eq_integral fun ⟨t, ht, e⟩ ↦ hne t ht e]
  simp only [inv_mul_eq_div]
  rw [h, hclosed]
  push_cast
  field_simp
  ring

/-- **The angular integral is the variation of a continuous argument.** For `c` absolutely
continuous and nowhere zero on `[[a, b]]`, and any continuous argument `θ` of `c` there,
`∫_a^b Im (c' / c) = θ b - θ a`. -/
theorem integral_realWindingIntegrand_eq_sub (hc : AbsolutelyContinuousOnInterval c a b)
    (hne : ∀ t ∈ uIcc a b, c t ≠ 0) (hθ : ContinuousOn θ (uIcc a b))
    (hlift : ∀ t ∈ uIcc a b, c t = ‖c t‖ * exp (I * θ t)) :
    ∫ t in a..b, realWindingIntegrand (c t) (deriv c t) = θ b - θ a := by
  have h := congrArg im (hc.integral_deriv_div_eq_log_norm_add_I_mul_sub hne hθ hlift)
  rw [← RCLike.im_to_complex,
    ← intervalIntegral.intervalIntegral_im (hc.intervalIntegrable_deriv_div hne)] at h
  simpa only [RCLike.im_to_complex, realWindingIntegrand_def, inv_mul_eq_div, add_im, ofReal_im,
    mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add] using h

/-- **The variation of a continuous argument of a direction compared with an arc.** Let `z` be
absolutely continuous on `[[a, b]]` and let `θ` be a continuous argument of `W` there. If `W / z`
stays in the slit plane, then `θ` varies by the angular integral of `z` plus the change of the
principal argument of `W / z`. Only `θ`, not `W`, is assumed continuous. -/
theorem sub_eq_integral_realWindingIntegrand_add_arg_div_sub_arg_div {z W : ℝ → ℂ}
    (hz : AbsolutelyContinuousOnInterval z a b) (hθ : ContinuousOn θ (uIcc a b))
    (hlift : ∀ t ∈ uIcc a b, W t = ‖W t‖ * exp (I * θ t))
    (hslit : ∀ t ∈ uIcc a b, W t / z t ∈ slitPlane) :
    θ b - θ a = (∫ t in a..b, realWindingIntegrand (z t) (deriv z t)) +
      (W b / z b).arg - (W a / z a).arg := by
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : W t ≠ 0 ∧ z t ≠ 0 :=
    div_ne_zero_iff.mp (slitPlane_ne_zero (hslit t ht))
  set u : ℝ → ℂ := fun t ↦ exp (I * θ t) / z t
  have hu (t : ℝ) (ht : t ∈ uIcc a b) : u t = ((‖W t‖⁻¹ : ℝ) : ℂ) * (W t / z t) := by
    have hW : (‖W t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht).1)
    simp only [u]
    nth_rw 2 [hlift t ht]
    push_cast
    field_simp
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < ‖W t‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hne t ht).1)
  have hus (t : ℝ) (ht : t ∈ uIcc a b) : u t ∈ slitPlane := by
    rw [hu t ht]
    exact TauCeti.ofReal_mul_mem_slitPlane (hpos t ht) (hslit t ht)
  have harg (t : ℝ) (ht : t ∈ uIcc a b) : (u t).arg = (W t / z t).arg := by
    rw [hu t ht, arg_ofReal_mul (hpos t ht)]
  have huc : ContinuousOn u (uIcc a b) :=
    ((continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn hθ)))).div hz.continuousOn fun t ht ↦ (hne t ht).2
  have hψ : ContinuousOn (fun t ↦ θ t - (u t).arg) (uIcc a b) :=
    hθ.sub fun t ht ↦ (continuousAt_arg (hus t ht)).comp_continuousWithinAt (huc t ht)
  have hψlift (t : ℝ) (ht : t ∈ uIcc a b) :
      z t = ‖z t‖ * exp (I * ((θ t - (u t).arg : ℝ) : ℂ)) := by
    have hz0 := (hne t ht).2
    have hnu : ‖u t‖ = ‖z t‖⁻¹ := by
      simp only [u, norm_div, norm_exp_I_mul_ofReal, one_div]
    have hpolar : u t = ((‖z t‖⁻¹ : ℝ) : ℂ) * exp (I * (u t).arg) := by
      rw [← hnu, mul_comm I]
      exact (norm_mul_exp_arg_mul_I (u t)).symm
    have hzu : z t = exp (I * θ t) / u t := by
      simp only [u]
      field_simp
    generalize (u t).arg = A at hpolar
    rw [hzu, hpolar]
    push_cast
    rw [mul_sub, exp_sub]
    field_simp
    simp [norm_exp_I_mul_ofReal]
  have h := hz.integral_realWindingIntegrand_eq_sub (fun t ht ↦ (hne t ht).2) hψ hψlift
  rw [harg a left_mem_uIcc, harg b right_mem_uIcc] at h
  linarith

end AbsolutelyContinuousOnInterval

namespace Complex

/-- **The jump of a principal argument at a corner.** As `v` turns from `a` to `b` through the
angle `arg (b / a)`, the principal argument of `w / v` drops by exactly `arg (b / a)`, provided
`w / v` stays in the slit plane along the way. -/
theorem arg_div_sub_arg_div_eq_arg_div {w a b : ℂ} (hb : b ≠ 0)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, w / (exp (↑(r * (b / a).arg) * I) * a) ∈ slitPlane) :
    (w / a).arg - (w / b).arg = (b / a).arg := by
  set α := (b / a).arg
  set γ : ℝ → ℂ := fun r ↦ w / (exp (↑(r * α) * I) * a)
  have hγ0 : γ 0 = w / a := by simp [γ]
  have hw : w ≠ 0 ∧ a ≠ 0 := by
    have h0 := slitPlane_ne_zero (h 0 ⟨le_rfl, zero_le_one⟩)
    simpa [not_or] using h0
  have hba : b / a ≠ 0 := div_ne_zero hb hw.2
  have hγ1 : γ 1 = ((‖b / a‖ : ℝ) : ℂ) * (w / b) := by
    have hn : (‖b / a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hba)
    have hexp : exp (α * I) = b / a / ‖b / a‖ := by
      rw [eq_div_iff hn, mul_comm]
      exact norm_mul_exp_arg_mul_I (b / a)
    simp only [γ, one_mul, hexp]
    field_simp [hw.2]
  have hcont : ContinuousOn (fun r ↦ (γ r).arg) (Icc 0 1) := by
    have hγc : Continuous γ :=
      continuous_const.div (by fun_prop) fun r ↦ mul_ne_zero (exp_ne_zero _) hw.2
    exact fun r hr ↦
      (continuousAt_arg (h r hr)).comp_continuousWithinAt (f := γ) hγc.continuousWithinAt
  have hpolar (r : ℝ) : γ r = ‖γ r‖ * exp (I * ((w / a).arg - r * α : ℝ)) := by
    have hγn : ‖γ r‖ = ‖w / a‖ := by
      simp only [γ, div_mul_eq_div_div_swap, norm_div, norm_exp_ofReal_mul_I, div_one]
    rw [hγn]
    push_cast
    rw [mul_sub, exp_sub, ← mul_div_assoc, mul_comm I, norm_mul_exp_arg_mul_I]
    simp only [γ]
    push_cast
    ring_nf
  have key := TauCeti.Contour.sub_eq_sub_of_eq_norm_mul_exp isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (fun r hr ↦ slitPlane_ne_zero (h r hr)) hcont (by fun_prop)
    (fun r _ ↦ by rw [mul_comm I]; exact (norm_mul_exp_arg_mul_I (γ r)).symm)
    (fun r _ ↦ hpolar r)
  rw [hγ0, hγ1, arg_ofReal_mul (norm_pos_iff.mpr hba)] at key
  linarith

end Complex
