/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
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
  have himage : (fun s : ℝ ↦ s ^ 2 * ζ) '' Ioc 0 1 = Ioc 0 ζ := by
    ext v
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨by positivity, mul_le_of_le_one_left hζ.le (pow_le_one₀ hs0.le hs1)⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨√(v / ζ), ⟨Real.sqrt_pos.2 (by positivity), ?_⟩, ?_⟩
      · exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rwa [one_pow, div_le_one hζ]⟩
      · simp only [Real.sq_sqrt (div_pos hv0 hζ).le, div_mul_cancel₀ v hζ.ne']
  have hinj : InjOn (fun s : ℝ ↦ s ^ 2 * ζ) (Ioc 0 1) := fun s hs t ht hst ↦
    (pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).1 (mul_right_cancel₀ hζ.ne' hst)
  have hsqrt : ((√ζ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hζ).ne'
  rw [turningPointAverage_of_pos hζ, intervalIntegral.integral_of_le hζ.le,
    intervalIntegral.integral_of_le zero_le_one, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun s _ ↦ ((hasDerivAt_pow 2 s).mul_const ζ).hasDerivWithinAt) hinj,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have habs : |((2 : ℕ) : ℝ) * s ^ (2 - 1) * ζ| = 2 * s * (√ζ * √ζ) := by
    rw [Real.mul_self_sqrt hζ.le, abs_of_nonneg (by have := hs.1; positivity)]
    norm_num
  simp only [habs, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le, Complex.real_smul]
  push_cast
  field_simp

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
