/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Argument.Variation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Polar
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Backlund
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics

/-!
# The Riemann–von Mangoldt formula

Let `N(T)` be the number of zeros of the completed zeta function `Λ` in `0 ≤ Re s ≤ 1`,
`0 < Im s ≤ T`, counted with multiplicity (`riemannZetaData.zeroCountingFunction T`). For `T > 0`
such that `ζ` has no zero `σ + iT` with `1/2 ≤ σ < 1`,

`N(T) = ϑ(T)/π + 1 + S(T)`,

where `ϑ` is the Riemann–Siegel theta function and `S(T)` is Titchmarsh's `S(T)`. The count is the
variation of a continuous argument of `s (s - 1) Γℝ(s) ζ(s)` along the path
`2 → 2 + iT → 1/2 + iT`, divided by `π`. Along this path the factor `s (s - 1)` contributes `π`,
the factor `Γℝ(s)` contributes `ϑ(T)` and the factor `ζ(s)` contributes `π S(T)`.

With the Stirling asymptotic of `ϑ` and Backlund's bound `S(T) = O(log T)`, this gives the
Riemann–von Mangoldt formula `N(T) = (T/2π) log (T/(2πe)) + O(log T)` for `T ≥ 2`. Its extension
to heights carrying a zero uses the right-continuity of `N`: just above such a height there is no
further zero, and the main term is continuous.

## Main results

* `TauCeti.LFunctions.zeroCountingFunction_riemannZetaData_eq`:
  `N(T) = ϑ(T)/π + 1 + S(T)` at every height `T > 0` that is not the ordinate of a zero.
* `TauCeti.LFunctions.riemannVonMangoldt`: there is `C` with
  `|N(T) - (T/2π) log (T/(2πe))| ≤ C log T` for every `T ≥ 2`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §§9.3–9.4, Theorem 9.4.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 15.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti.LFunctions

/-- A logarithm of the factor `s (s - 1) Γℝ(s)` of the entire completion of `ζ`, continuous on
`Re s > 0` off the half-line `s ≤ 1`. -/
private noncomputable def xiFactorLog (s : ℂ) : ℂ :=
  log s + log (s - 1) + logGamma (s / 2) - s / 2 * Real.log π

/-- On `Re s > 0`, away from the pole at `1`, the entire completion of `ζ` is
`exp (xiFactorLog s) ζ(s)`. -/
private theorem zetaEntireCompletion_eq_exp_mul {s : ℂ} (hs : 0 < s.re)
    (hs1 : s - 1 ∈ slitPlane) :
    zetaEntireCompletion s = exp (xiFactorLog s) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs1' : s - 1 ≠ 0 := slitPlane_ne_zero hs1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hhalf : s / 2 ∈ slitPlane := Or.inl (by simpa using hs)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ : exp (logGamma (s / 2) - s / 2 * Real.log π) = Gammaℝ s := by
    rw [exp_sub, exp_logGamma hhalf, Gammaℝ_def, cpow_def_of_ne_zero hπ,
      ← ofReal_log Real.pi_pos.le, div_eq_mul_inv, ← exp_neg]
    ring_nf
  rw [xiFactorLog, zetaEntireCompletion_eq_mul hs0 (sub_ne_zero.mp hs1'),
    riemannZeta_def_of_ne_zero hs0, add_sub_assoc, exp_add, exp_add, exp_log hs0, exp_log hs1', hΓ]
  field_simp

/-- The path defining `S(T)` stays in `Re s ≥ 1/2`. -/
private theorem half_le_re_riemannZetaSPath {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    1 / 2 ≤ (riemannZetaSPath T t).re := by
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h]
    norm_num
  · rw [riemannZetaSPath_of_one_le h]
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    linarith [ht.2]

/-- At positive height, the path defining `S(T)` keeps `s - 1` off the slit `(-∞, 0]`. -/
private theorem riemannZetaSPath_sub_one_mem_slitPlane {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc (0 : ℝ) 2) : riemannZetaSPath T t - 1 ∈ slitPlane := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact Or.inl (by norm_num)
  refine Or.inr ?_
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h]
    simp [ht0.ne', hT.ne']
  · rw [riemannZetaSPath_of_one_le h]
    simp [hT.ne']

/-- At positive height, the imaginary part of `xiFactorLog` is continuous along the path. -/
private theorem continuousOn_im_xiFactorLog_riemannZetaSPath {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t ↦ (xiFactorLog (riemannZetaSPath T t)).im) (Icc 0 2) := by
  set γ := riemannZetaSPath T
  have hγc : ContinuousOn γ (Icc 0 2) :=
    (isPiecewiseC1On_riemannZetaSPath T).continuousOn.mono (by simp)
  refine continuous_im.comp_continuousOn fun t ht ↦ ?_
  have hc := hγc t ht
  have hre : 0 < (γ t).re := lt_of_lt_of_le (by norm_num) (half_le_re_riemannZetaSPath ht)
  have h1 : ContinuousAt log (γ t) := continuousAt_clog (Or.inl hre)
  have h2 : ContinuousAt log (γ t - 1) :=
    continuousAt_clog (riemannZetaSPath_sub_one_mem_slitPlane hT ht)
  have h3 : ContinuousAt logGamma (γ t / 2) :=
    (analyticOnNhd_logGamma _ (Or.inl (by simpa using hre))).continuousAt
  have h2' : ContinuousWithinAt (fun t ↦ log (γ t - 1)) (Icc 0 2) t :=
    h2.comp_continuousWithinAt (f := fun t ↦ γ t - 1) (hc.sub continuousWithinAt_const)
  have h3' : ContinuousWithinAt (fun t ↦ logGamma (γ t / 2)) (Icc 0 2) t :=
    h3.comp_continuousWithinAt (f := fun t ↦ γ t / 2) (hc.div_const 2)
  exact (((h1.comp_continuousWithinAt hc).add h2').add h3').sub
    ((hc.div_const 2).mul continuousWithinAt_const)

/-- At the start `2` of the path, `xiFactorLog` is real. -/
private theorem im_xiFactorLog_two : (xiFactorLog 2).im = 0 := by
  norm_num [xiFactorLog, log_im]

/-- At the end `1/2 + iT` of the path, `T > 0`, the imaginary part of `xiFactorLog` is
`π + ϑ(T)`: the arguments of `s` and `s - 1` add up to `π`, and the archimedean factor contributes
the Riemann–Siegel theta function. -/
private theorem im_xiFactorLog_half_add {T : ℝ} (hT : 0 < T) :
    (xiFactorLog (1 / 2 + T * I)).im = π + riemannSiegelTheta T := by
  have hne : (1 / 2 + T * I : ℂ).im ≠ 0 := by simp [hT.ne']
  have h1 : (1 / 2 + T * I - 1 : ℂ) = -(starRingEnd ℂ) (1 / 2 + T * I) := by
    apply Complex.ext <;> norm_num
  have ha : arg (1 / 2 + T * I) + arg (1 / 2 + T * I - 1) = π := by
    have hπ : arg (1 / 2 + T * I) ≠ π := fun h ↦ hne (arg_eq_pi_iff.mp h).2
    rw [h1, arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hT), arg_conj]
    simp only [hπ, ↓reduceIte]
    ring
  have hz : (1 / 2 + T * I : ℂ) / 2 = 1 / 4 + (T : ℂ) / 2 * I := by ring
  simp only [xiFactorLog, sub_im, add_im, log_im, hz, riemannSiegelTheta_eq_im_logGamma_sub]
  rw [mul_im]
  simp
  linarith

/-- **`N(T) = ϑ(T)/π + 1 + S(T)`.** At every height `T > 0` at which `ζ` has no zero
`σ + iT` with `1/2 ≤ σ < 1`, the number of zeros of the completed zeta function in
`0 ≤ Re s ≤ 1`, `0 < Im s ≤ T` is `ϑ(T)/π + 1 + S(T)`, with `ϑ` the Riemann–Siegel theta
function and `S` Titchmarsh's `S(T)`. -/
theorem zeroCountingFunction_riemannZetaData_eq {T : ℝ} (hT : 0 < T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    (riemannZetaData.zeroCountingFunction T : ℝ) =
      riemannSiegelTheta T / π + 1 + riemannZetaS T := by
  -- The factor `ζ` has a continuous argument `θ` along the path starting from `0`; adding the
  -- imaginary part of `xiFactorLog` gives a continuous argument of the entire completion.
  obtain ⟨θ, hθ, hlift, hθ0, hS⟩ := exists_riemannZetaS_eq_div_pi hT.ne' havoid
  set γ := riemannZetaSPath T
  have hre : ∀ t ∈ Icc (0 : ℝ) 2, 0 < (γ t).re := fun t ht ↦
    lt_of_lt_of_le (by norm_num) (half_le_re_riemannZetaSPath ht)
  have hξ : ∀ t ∈ Icc (0 : ℝ) 2, zetaEntireCompletion (γ t) =
      exp (xiFactorLog (γ t)) * riemannZeta (γ t) := fun t ht ↦
    zetaEntireCompletion_eq_exp_mul (hre t ht) (riemannZetaSPath_sub_one_mem_slitPlane hT ht)
  have hlift' : ∀ t ∈ Icc (0 : ℝ) 2, zetaEntireCompletion (γ t) =
      ‖zetaEntireCompletion (γ t)‖ * exp (I * ((xiFactorLog (γ t)).im + θ t : ℝ)) := by
    intro t ht
    rw [hξ t ht]
    calc exp (xiFactorLog (γ t)) * riemannZeta (γ t)
        = (‖exp (xiFactorLog (γ t))‖ * exp ((xiFactorLog (γ t)).im * I)) *
            (‖riemannZeta (γ t)‖ * exp (I * θ t)) := by
          rw [norm_exp_mul_exp_im_mul_I, ← hlift t ht]
      _ = ‖exp (xiFactorLog (γ t)) * riemannZeta (γ t)‖ *
            exp (I * ((xiFactorLog (γ t)).im + θ t : ℝ)) := by
          rw [norm_mul, ofReal_mul, ofReal_add, mul_add, exp_add,
            mul_comm I ((xiFactorLog (γ t)).im : ℂ)]
          ring
  have hu : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
  have hint := AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_log_norm_add_I_mul_sub
    (isPiecewiseC1On_riemannZetaSPath T).absolutelyContinuousOnInterval
    (fun t _ ↦ differentiable_zetaEntireCompletion.analyticAt _)
    (fun t ht ↦ by
      rw [hξ t (hu ▸ ht)]
      exact mul_ne_zero (exp_ne_zero _) (riemannZeta_riemannZetaSPath_ne_zero havoid (hu ▸ ht).2))
    (hu ▸ (continuousOn_im_xiFactorLog_riemannZetaSPath hT).add hθ) (hu ▸ hlift')
  -- The count is `π⁻¹` times the variation of this argument.
  have hcount := pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion hT.le
    havoid
  rw [hint] at hcount
  simp only [Pi.add_apply, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul,
    zero_add, riemannZetaSPath_zero, riemannZetaSPath_two, im_xiFactorLog_two,
    im_xiFactorLog_half_add hT, hθ0] at hcount
  rw [hS]
  field_simp
  linarith

/-- If the zero count does not grow from `T ≥ 0` to `T' > T`, then `ζ` has no zero `σ + iT'` with
`1/2 ≤ σ < 1`. -/
private theorem riemannZeta_ne_zero_of_zeroCountingFunction_eq {T T' : ℝ} (hT : 0 ≤ T)
    (hTT' : T < T')
    (h : riemannZetaData.zeroCountingFunction T' = riemannZetaData.zeroCountingFunction T) :
    ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T' * I) ≠ 0 := by
  intro σ hσ hz
  have hsplit := riemannZetaData.zeroCountingFunction_eq_add hT hTT'.le
  rw [h] at hsplit
  have h0 : zeroCount riemannZetaData.completed univ (Icc 0 1 ×ℂ Ioc T T') = 0 := by omega
  rw [zeroCount_eq_zero_iff (zeroCount_support_finite_of_subset_reProdIm_Icc
    (σ₁ := 0) (σ₂ := 1) (t₁ := T) (t₂ := T') (R := Icc 0 1 ×ℂ Ioc T T') (subset_univ _)
    (fun z hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2⟩))] at h0
  have hmem : (σ + T' * I : ℂ) ∈ Icc 0 1 ×ℂ Ioc T T' := by
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im]
    norm_num
    exact ⟨⟨by linarith [hσ.1], hσ.2.le⟩, hTT'⟩
  have hpos := zero_lt_divisor_completedRiemannZeta_iff_mem_Ioo.mpr
    ⟨hz, by simpa using ⟨by linarith [hσ.1], hσ.2⟩⟩
  have := h0 _ hmem
  rw [riemannZetaData_completed] at this
  omega

/-- The Riemann–von Mangoldt bound at heights that are not ordinates of zeros. -/
private theorem exists_abs_zeroCountingFunction_sub_le_of_avoid :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → (∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) →
      |(riemannZetaData.zeroCountingFunction T : ℝ) -
          T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))| ≤ C * Real.log T := by
  obtain ⟨C, hC⟩ := exists_abs_riemannZetaS_le_mul_log
  refine ⟨2 / Real.log 2 + C, fun T hT havoid ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  -- The Stirling error of `ϑ(T)/π + 1` against the main term shifted by `7/8`.
  have htheta : |riemannSiegelTheta T / π + 1 -
      T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8| ≤ 1 / 6 := by
    rw [riemannSiegelTheta_div_pi_add_one_sub_sub_eq, abs_div, abs_of_pos Real.pi_pos,
      div_le_iff₀ Real.pi_pos]
    refine (abs_riemannSiegelTheta_sub_le hT0).trans ?_
    rw [div_le_iff₀ hT0]
    nlinarith [Real.pi_gt_three]
  have htwo : 2 ≤ 2 / Real.log 2 * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith
  rw [zeroCountingFunction_riemannZetaData_eq hT0 havoid]
  have hS := hC T hT havoid
  calc _ ≤ |riemannSiegelTheta T / π + 1 -
        T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8| + 7 / 8 +
          |riemannZetaS T| := by
        have heq : riemannSiegelTheta T / π + 1 + riemannZetaS T -
            T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) =
              (riemannSiegelTheta T / π + 1 -
                T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8) + 7 / 8 +
                riemannZetaS T := by ring
        rw [heq]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
    _ ≤ _ := by nlinarith

/-- **The Riemann–von Mangoldt formula.** The number `N(T)` of zeros of the completed zeta function
in `0 ≤ Re s ≤ 1`, `0 < Im s ≤ T`, counted with multiplicity, satisfies
`N(T) = (T/2π) log (T/(2πe)) + O(log T)` for every `T ≥ 2`, including heights that are
ordinates of zeros. -/
theorem riemannVonMangoldt :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      |(zeroCount completedRiemannZeta univ (Icc (0 : ℝ) 1 ×ℂ Ioc (0 : ℝ) T) : ℝ) -
          T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))| ≤ C * Real.log T := by
  obtain ⟨C, hC⟩ := exists_abs_zeroCountingFunction_sub_le_of_avoid
  refine ⟨C, fun T hT ↦ ?_⟩
  rw [← riemannZetaData_completed, ← AnalyticLFunctionData.zeroCountingFunction_def]
  set N := (riemannZetaData.zeroCountingFunction T : ℝ)
  set M : ℝ → ℝ := fun T ↦ T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))
  have hT0 : 0 < T := by linarith
  -- Just above `T` the count does not grow, so those heights carry no zero, and the bound holds
  -- there with the count at `T`.
  have hev : ∀ᶠ T' in 𝓝[>] T, |N - M T'| - C * Real.log T' ≤ 0 := by
    filter_upwards [nhdsWithin_mono T Ioi_subset_Ici_self
      (riemannZetaData.eventuallyEq_zeroCountingFunction_nhdsGE T), self_mem_nhdsWithin]
      with T' hN hT'
    have havoid := riemannZeta_ne_zero_of_zeroCountingFunction_eq hT0.le hT' hN
    have h := hC T' (hT.trans hT'.le) havoid
    rw [hN] at h
    linarith
  -- The bound passes to `T` by continuity of the main term and of `log`.
  have hM : ContinuousAt M T := by
    have hne : T / (2 * π * Real.exp 1) ≠ 0 := by positivity
    exact ContinuousAt.mul (by fun_prop)
      ((Real.continuousAt_log hne).comp (f := fun T' ↦ T' / (2 * π * Real.exp 1)) (by fun_prop))
  have hcont : ContinuousAt (fun T' ↦ |N - M T'| - C * Real.log T') T :=
    ((continuousAt_const.sub hM).abs).sub
      (continuousAt_const.mul (Real.continuousAt_log hT0.ne'))
  have := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  linarith

end TauCeti.LFunctions
