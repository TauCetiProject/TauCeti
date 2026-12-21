/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# The averaging operator of the turning point expansions

The coefficients of the uniform Airy expansions at a turning point are defined with the average

`I(ζ) = ζ ^ (-1/2) ∫₀^ζ h(v) v ^ (-1/2) dv` for `ζ > 0`, `I(0) = 2 h(0)`, and
`I(ζ) = (-ζ) ^ (-1/2) ∫_ζ^0 h(v) (-v) ^ (-1/2) dv` for `ζ < 0`.

The substitution `v = s² ζ` removes both singularities: on both sides of `0`, and at `0`,

`I(ζ) = 2 ∫₀¹ h(s² ζ) ds`.

So `I` is as smooth as `h`, across the turning point `ζ = 0` too.

## Main definitions

* `TauCeti.turningPointAverage`: the average `I` of a function `h : ℝ → ℂ`.

## Main results

* `TauCeti.turningPointAverage_eq_integral`: the formula `I(ζ) = 2 ∫₀¹ h(s² ζ) ds`.
* `TauCeti.turningPointAverage_smul`, `TauCeti.turningPointAverage_neg`,
  `TauCeti.turningPointAverage_add`, `TauCeti.turningPointAverage_sub`: linearity in `h`.
* `TauCeti.sqrt_mul_turningPointAverage`, `TauCeti.sqrt_neg_mul_turningPointAverage`: the
  integrals `√|ζ| I(ζ)` on the two sides of `0`.
* `TauCeti.hasDerivAt_sqrt_mul_turningPointAverage_of_pos`,
  `TauCeti.hasDerivAt_sqrt_neg_mul_turningPointAverage_of_neg`: the characterizing derivatives
  `d/dζ (√|ζ| I(ζ)) = ± h(ζ) / √|ζ|` for `ζ ≷ 0`, where `h` is continuous.
* `TauCeti.contDiffOn_turningPointAverage_of_convex`: if `h` is `Cⁿ` on a convex set containing
  `0`, so is `I`.
* `TauCeti.contDiffOn_turningPointAverage`: the same on an open interval with endpoints in `EReal`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 11, Lemma 7.1,
  p. 410.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The average of `h : ℝ → ℂ` used in the uniform expansions at a turning point:
`ζ ^ (-1/2) ∫₀^ζ h(v) v ^ (-1/2) dv` for `ζ > 0`, `2 h(0)` at `0`, and
`(-ζ) ^ (-1/2) ∫_ζ^0 h(v) (-v) ^ (-1/2) dv` for `ζ < 0`. Where the integral does not converge, it is
`0` by convention. -/
noncomputable def turningPointAverage (h : ℝ → ℂ) (ζ : ℝ) : ℂ :=
  if 0 < ζ then ((√ζ : ℝ) : ℂ)⁻¹ * ∫ v in (0 : ℝ)..ζ, h v / ((√v : ℝ) : ℂ)
  else if ζ = 0 then 2 * h 0
  else ((√(-ζ) : ℝ) : ℂ)⁻¹ * ∫ v in ζ..0, h v / ((√(-v) : ℝ) : ℂ)

variable {h : ℝ → ℂ} {ζ : ℝ}

/-- The average at `0` is `2 h(0)`. -/
@[simp]
theorem turningPointAverage_zero : turningPointAverage h 0 = 2 * h 0 := by
  rw [turningPointAverage, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- The average at a point `ζ > 0`. -/
theorem turningPointAverage_of_pos (hζ : 0 < ζ) : turningPointAverage h ζ =
    ((√ζ : ℝ) : ℂ)⁻¹ * ∫ v in (0 : ℝ)..ζ, h v / ((√v : ℝ) : ℂ) := by
  rw [turningPointAverage, ite_eq_left hζ]

/-- The average at a point `ζ < 0`. -/
theorem turningPointAverage_of_neg (hζ : ζ < 0) : turningPointAverage h ζ =
    ((√(-ζ) : ℝ) : ℂ)⁻¹ * ∫ v in ζ..0, h v / ((√(-v) : ℝ) : ℂ) := by
  rw [turningPointAverage, ite_eq_right hζ.not_gt, ite_eq_right hζ.ne]

/-- The average commutes with the reflection `v ↦ -v`. -/
theorem turningPointAverage_comp_neg (h : ℝ → ℂ) (ζ : ℝ) :
    turningPointAverage (fun v ↦ h (-v)) ζ = turningPointAverage h (-ζ) := by
  rcases lt_trichotomy ζ 0 with hζ | rfl | hζ
  · rw [turningPointAverage_of_neg hζ, turningPointAverage_of_pos (neg_pos.2 hζ),
      intervalIntegral.integral_comp_neg fun v ↦ h v / ((√v : ℝ) : ℂ), neg_zero]
  · simp
  · rw [turningPointAverage_of_pos hζ, turningPointAverage_of_neg (neg_neg_iff_pos.2 hζ),
      ← neg_zero, ← intervalIntegral.integral_comp_neg fun v ↦ h v / ((√(-v) : ℝ) : ℂ)]
    simp

/-- The substitution `v = s² ζ` for `ζ > 0`. -/
private theorem turningPointAverage_eq_integral_of_pos (h : ℝ → ℂ) (hζ : 0 < ζ) :
    turningPointAverage h ζ = 2 * ∫ s in (0 : ℝ)..1, h (s ^ 2 * ζ) := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := fun s : ℝ ↦ s ^ 2 * ζ) (f' := fun s ↦ 2 * s * ζ)
    (g := fun v ↦ h v / ((√v : ℝ) : ℂ)) (a := 0) (b := 1) (by fun_prop)
    (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).mul_const ζ)
    (fun s hs ↦ by
      have : 0 < s := by simpa using hs.1
      positivity)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, one_pow,
    one_mul] at hsub
  have hsqrt : ((√ζ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hζ).ne'
  rw [turningPointAverage_of_pos hζ, ← hsub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  have hs0 : 0 < s := by simpa using hs.1
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  -- `√(s² ζ) = s √ζ` and `ζ = √ζ √ζ`
  have hroot : √(s ^ 2 * ζ) = s * √ζ := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
  have hζ' : (ζ : ℂ) = ((√ζ : ℝ) : ℂ) * ((√ζ : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hζ.le).symm
  simp only [Function.comp_apply, hroot, Complex.real_smul]
  push_cast
  field_simp
  rw [hζ']
  ring

/-- **The average without singularities.** For every `h` and every `ζ`, of either sign or zero,
`I(ζ) = 2 ∫₀¹ h(s² ζ) ds`. If `h` is not integrable, both sides are `0` by convention. -/
theorem turningPointAverage_eq_integral (h : ℝ → ℂ) (ζ : ℝ) :
    turningPointAverage h ζ = 2 * ∫ s in (0 : ℝ)..1, h (s ^ 2 * ζ) := by
  rcases lt_trichotomy ζ 0 with hζ | rfl | hζ
  · rw [← neg_neg ζ, ← turningPointAverage_comp_neg,
      turningPointAverage_eq_integral_of_pos _ (neg_pos.2 hζ)]
    simp only [mul_neg]
  · simp
  · exact turningPointAverage_eq_integral_of_pos h hζ

/-- The average of a constant `c` is `2 c`. -/
@[simp]
theorem turningPointAverage_const (c : ℂ) (ζ : ℝ) : turningPointAverage (fun _ ↦ c) ζ = 2 * c := by
  simp [turningPointAverage_eq_integral]

/-- The average is homogeneous: `I(c h) = c I(h)`. -/
@[simp]
theorem turningPointAverage_smul (c : ℂ) (h : ℝ → ℂ) (ζ : ℝ) :
    turningPointAverage (c • h) ζ = c • turningPointAverage h ζ := by
  simp only [turningPointAverage_eq_integral, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The average of `-h` is `-I(h)`. -/
@[simp]
theorem turningPointAverage_neg (h : ℝ → ℂ) (ζ : ℝ) :
    turningPointAverage (-h) ζ = -turningPointAverage h ζ := by
  simp [turningPointAverage_eq_integral]

/-- The average is additive at `ζ` when `s ↦ h₁(s² ζ)` and `s ↦ h₂(s² ζ)` are integrable on
`[0, 1]`, for instance when `h₁` and `h₂` are continuous between `0` and `ζ`. -/
theorem turningPointAverage_add {h₁ h₂ : ℝ → ℂ}
    (hh₁ : IntervalIntegrable (fun s ↦ h₁ (s ^ 2 * ζ)) volume 0 1)
    (hh₂ : IntervalIntegrable (fun s ↦ h₂ (s ^ 2 * ζ)) volume 0 1) :
    turningPointAverage (h₁ + h₂) ζ = turningPointAverage h₁ ζ + turningPointAverage h₂ ζ := by
  simp only [turningPointAverage_eq_integral, Pi.add_apply,
    intervalIntegral.integral_add hh₁ hh₂, mul_add]

/-- The average of a difference, under the integrability hypotheses of
`turningPointAverage_add`. -/
theorem turningPointAverage_sub {h₁ h₂ : ℝ → ℂ}
    (hh₁ : IntervalIntegrable (fun s ↦ h₁ (s ^ 2 * ζ)) volume 0 1)
    (hh₂ : IntervalIntegrable (fun s ↦ h₂ (s ^ 2 * ζ)) volume 0 1) :
    turningPointAverage (h₁ - h₂) ζ = turningPointAverage h₁ ζ - turningPointAverage h₂ ζ := by
  simp only [turningPointAverage_eq_integral, Pi.sub_apply,
    intervalIntegral.integral_sub hh₁ hh₂, mul_sub]

/-- `√ζ I(ζ) = ∫₀^ζ h(v) v ^ (-1/2) dv`. For `ζ ≤ 0` both sides are `0`, since `√v = 0` for
`v ≤ 0`. -/
theorem sqrt_mul_turningPointAverage (h : ℝ → ℂ) (ζ : ℝ) :
    ((√ζ : ℝ) : ℂ) * turningPointAverage h ζ = ∫ v in (0 : ℝ)..ζ, h v / ((√v : ℝ) : ℂ) := by
  rcases le_or_gt ζ 0 with hζ | hζ
  · have hz : ∫ v in (0 : ℝ)..ζ, h v / ((√v : ℝ) : ℂ) = ∫ _ in (0 : ℝ)..ζ, (0 : ℂ) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_ge hζ] at hv
        simp [Real.sqrt_eq_zero'.2 hv.2]
    rw [hz, intervalIntegral.integral_zero, Real.sqrt_eq_zero'.2 hζ, Complex.ofReal_zero,
      zero_mul]
  · have hsqrt : ((√ζ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hζ).ne'
    rw [turningPointAverage_of_pos hζ, mul_inv_cancel_left₀ hsqrt]

/-- `√(-ζ) I(ζ) = ∫_ζ^0 h(v) (-v) ^ (-1/2) dv`, the counterpart of
`sqrt_mul_turningPointAverage` for `ζ < 0`. For `ζ ≥ 0` both sides are `0`. -/
theorem sqrt_neg_mul_turningPointAverage (h : ℝ → ℂ) (ζ : ℝ) :
    ((√(-ζ) : ℝ) : ℂ) * turningPointAverage h ζ = ∫ v in ζ..0, h v / ((√(-v) : ℝ) : ℂ) := by
  have hpos := sqrt_mul_turningPointAverage (fun v ↦ h (-v)) (-ζ)
  rw [turningPointAverage_comp_neg, neg_neg] at hpos
  have hrefl := intervalIntegral.integral_comp_neg (a := 0) (b := -ζ)
    fun v ↦ h v / ((√(-v) : ℝ) : ℂ)
  simp only [neg_neg, neg_zero] at hrefl
  rw [hpos, hrefl]

/-- **The derivative of the average for `ζ > 0`.** If `h` is continuous on `[0, b)` and
`0 < ζ < b`, then `√ζ I(ζ)` has derivative `h(ζ) / √ζ` at `ζ`. -/
theorem hasDerivAt_sqrt_mul_turningPointAverage_of_pos {b : ℝ} (hh : ContinuousOn h (Ico 0 b))
    (hζ : 0 < ζ) (hζb : ζ < b) :
    HasDerivAt (fun ξ ↦ ((√ξ : ℝ) : ℂ) * turningPointAverage h ξ) (h ζ / ((√ζ : ℝ) : ℂ)) ζ := by
  have hg : ContinuousOn (fun v ↦ h v / ((√v : ℝ) : ℂ)) (Ioo 0 b) :=
    (hh.mono Ioo_subset_Ico_self).div (by fun_prop) fun v hv ↦ by
      exact_mod_cast (Real.sqrt_pos.2 hv.1).ne'
  -- the integrand is `h` times `v ^ (-1/2)`, which is integrable on `[0, ζ]`
  have hr : IntervalIntegrable (fun v : ℝ ↦ ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) volume 0 ζ := by
    have h' := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ζ)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    exact ⟨h'.1.ofReal, h'.2.ofReal⟩
  have hint : IntervalIntegrable (fun v ↦ h v / ((√v : ℝ) : ℂ)) volume 0 ζ := by
    refine (hr.continuousOn_mul (hh.mono ?_)).congr fun v hv ↦ ?_
    · rw [uIcc_of_le hζ.le]
      exact Icc_subset_Ico_right hζb
    · rw [uIoc_of_le hζ.le] at hv
      rw [Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv, div_eq_mul_inv,
        mul_comm]
  refine (intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg ζ ⟨hζ, hζb⟩)
    (hg.continuousAt (Ioo_mem_nhds hζ hζb))).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun ξ ↦ sqrt_mul_turningPointAverage h ξ

/-- **The derivative of the average for `ζ < 0`.** If `h` is continuous on `(a, 0]` and
`a < ζ < 0`, then `√(-ζ) I(ζ)` has derivative `-h(ζ) / √(-ζ)` at `ζ`. -/
theorem hasDerivAt_sqrt_neg_mul_turningPointAverage_of_neg {a : ℝ}
    (hh : ContinuousOn h (Ioc a 0)) (hζ : ζ < 0) (haζ : a < ζ) :
    HasDerivAt (fun ξ ↦ ((√(-ξ) : ℝ) : ℂ) * turningPointAverage h ξ)
      (-(h ζ / ((√(-ζ) : ℝ) : ℂ))) ζ := by
  -- reflect: `I_h(ξ) = I_{h ∘ neg}(-ξ)`, and `h ∘ neg` is continuous on `[0, -a)`
  have hh' : ContinuousOn (fun v ↦ h (-v)) (Ico 0 (-a)) :=
    hh.comp continuous_neg.continuousOn fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hd := (hasDerivAt_sqrt_mul_turningPointAverage_of_pos hh' (neg_pos.2 hζ)
    (neg_lt_neg haζ)).scomp ζ (hasDerivAt_neg ζ)
  simp only [neg_neg, Function.comp_def, turningPointAverage_comp_neg] at hd
  simpa using hd

/-- If `h` is `Cⁿ` on a convex set containing `0`, then so is its average. The set need not be
open, and `n = ∞` is allowed. -/
theorem contDiffOn_turningPointAverage_of_convex {s : Set ℝ} (hs : Convex ℝ s) (h0 : 0 ∈ s)
    {n : ℕ∞} (hh : ContDiffOn ℝ n h s) : ContDiffOn ℝ n (turningPointAverage h) s := by
  rcases s.subsingleton_or_nontrivial with hsub | hnt
  · exact contDiffOn_const.congr fun ζ hζ ↦ by rw [hsub hζ h0]
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.2 ^ 2 * p.1) (s ×ˢ Icc 0 1) s := fun p hp ↦
    hs.smul_mem_of_zero_mem h0 hp.1 ⟨sq_nonneg _, pow_le_one₀ hp.2.1 hp.2.2⟩
  have hint := hs.contDiffOn_parametric_primitive (convex_Icc (0 : ℝ) 1)
    (uniqueDiffOn_convex hs (hs.nontrivial_iff_nonempty_interior.1 hnt))
    (left_mem_Icc.2 zero_le_one) (hh.comp (by fun_prop) hmaps)
  refine (contDiffOn_const.mul (hint.comp (g := _) (f := fun ζ ↦ (ζ, (1 : ℝ))) (by fun_prop)
    fun ζ hζ ↦ ⟨hζ, right_mem_Icc.2 zero_le_one⟩)).congr fun ζ _ ↦
      turningPointAverage_eq_integral h ζ

/-- **Smoothness of the average across the turning point.** If `h` is `Cⁿ` on the open interval
`(α, β)`, with endpoints in `EReal` and `α < 0 < β`, then so is its average. -/
theorem contDiffOn_turningPointAverage {α β : EReal} (hα : α < 0) (hβ : 0 < β) {n : ℕ}
    (hh : ContDiffOn ℝ n h (((↑) : ℝ → EReal) ⁻¹' Ioo α β)) :
    ContDiffOn ℝ n (turningPointAverage h) (((↑) : ℝ → EReal) ⁻¹' Ioo α β) :=
  contDiffOn_turningPointAverage_of_convex (n := n)
    (ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone).convex
    ⟨by simpa using hα, by simpa using hβ⟩ hh

end TauCeti
