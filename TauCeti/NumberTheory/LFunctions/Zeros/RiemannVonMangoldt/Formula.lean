/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Argument
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Backlund
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Asymptotics

/-!
# The Riemann–von Mangoldt formula

Let `N(T)` be the number of zeros of the completed zeta function `Λ` with `0 < Im ρ ≤ T`,
counted with multiplicity (`TauCeti.LFunctions.AnalyticLFunctionData.zeroCountingFunction` of
`riemannZetaData`). This file proves the exact formula
`N(T) = ϑ(T)/π + 1 + S(T)` at every height `T > 0` at which `ζ` has no zero `σ + iT` with
`1/2 ≤ σ < 1`, where `ϑ` is the Riemann–Siegel theta function and `S(T)` is Titchmarsh's
argument of `ζ`, and from it the Riemann–von Mangoldt formula
`N(T) = (T/2π) log (T/2πe) + O(log T)` for every `T ≥ 2`.

The argument principle writes `π N(T)` as the imaginary part of the integral of `Ξ'/Ξ`, for the
entire completion `Ξ(s) = s (s - 1) π^(-s/2) Γ(s/2) ζ(s)`, along the path
`2 → 2 + iT → 1/2 + iT` defining `S(T)`. On that path `Ξ'/Ξ` is the sum of `ζ'/ζ` and the
derivative of the holomorphic function `log s + log (s - 1) - (s/2) log π + log Γ(s/2)`, so the
integral splits into `π S(T)` and an endpoint difference whose imaginary part is
`arg (1/2 + iT) + arg (-1/2 + iT) + ϑ(T) = π + ϑ(T)`. The asymptotic then combines the Stirling
expansion of `ϑ` with Backlund's bound `S(T) = O(log T)`. Heights at which `ζ` has a zero are
reached from the right: the ordinates of the zeros are isolated
(`TauCeti.eventually_nhdsNE_forall_riemannZeta_ne_zero`), and `N` is right-continuous.

## Main results

* `TauCeti.LFunctions.zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS`:
  `N(T) = ϑ(T)/π + 1 + S(T)` at every height `T > 0` avoiding the ordinates of zeros of `ζ`.
* `TauCeti.LFunctions.hasDerivAt_div_mul_log_div_add`: the derivative of the main term
  (t / 2π) log (t / 2πe) + 7/8.
* `TauCeti.LFunctions.riemannVonMangoldt`: `N(T) = (T/2π) log (T/2πe) + O(log T)` for `T ≥ 2`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §§9.2–9.4, Theorem 9.4.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §15.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Set
open scoped Real Topology Interval

namespace TauCeti.LFunctions

/-- The open set on which the archimedean part of the entire completion of zeta has the
holomorphic logarithm `riemannZetaArchLog`. -/
private def archLogDomain : Set ℂ := {s | 0 < s.re ∧ s - 1 ∈ slitPlane}

private theorem isOpen_archLogDomain : IsOpen archLogDomain :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_slitPlane.preimage (continuous_id.sub continuous_const))

/-- A holomorphic logarithm of `s (s - 1) π^(-s/2) Γ(s/2)` on `archLogDomain`. -/
private noncomputable def riemannZetaArchLog (s : ℂ) : ℂ :=
  log s + log (s - 1) - s / 2 * (Real.log π : ℂ) + logGamma (s / 2)

private theorem hasDerivAt_riemannZetaArchLog {s : ℂ} (hs : s ∈ archLogDomain) :
    HasDerivAt riemannZetaArchLog
      (s⁻¹ + (s - 1)⁻¹ + (digamma (s / 2) / 2 - (Real.log π : ℂ) / 2)) s := by
  have hs0 : s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hs.1)
  have hs2 : s / 2 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using hs.1))
  have h1 := hasDerivAt_log hs0
  have h2 := (hasDerivAt_log hs.2).comp_sub_const s 1
  have h3 := ((hasDerivAt_id s).div_const 2).mul_const (Real.log π : ℂ)
  have h4 := (hasDerivAt_logGamma hs2).comp s ((hasDerivAt_id s).div_const 2)
  convert ((h1.add h2).sub h3).add h4 using 1
  · rfl
  · ring

private theorem differentiableOn_riemannZetaArchLog :
    DifferentiableOn ℂ riemannZetaArchLog archLogDomain := fun _ hs ↦
  (hasDerivAt_riemannZetaArchLog hs).differentiableAt.differentiableWithinAt

/-- For `T > 0`, `arg (1/2 + iT) + arg (-1/2 + iT) = π`. -/
private theorem arg_add_arg_eq_pi {T : ℝ} (hT : 0 < T) :
    arg (1 / 2 + T * I) + arg (-1 / 2 + T * I) = π := by
  have hz : -1 / 2 + T * I = -conj (1 / 2 + T * I) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
    ring
  rw [hz, arg_neg_conj_of_im_pos (by simpa using hT)]
  ring

/-- The imaginary part of the change of `riemannZetaArchLog` from `2` to `1/2 + iT` is
`π + ϑ(T)`. -/
private theorem im_riemannZetaArchLog_sub {T : ℝ} (hT : 0 < T) :
    (riemannZetaArchLog (1 / 2 + T * I) - riemannZetaArchLog 2).im =
      π + riemannSiegelTheta T := by
  have h2 : riemannZetaArchLog 2 = (Real.log 2 - Real.log π : ℝ) := by
    simp only [riemannZetaArchLog]
    norm_num [logGamma_one, ← ofReal_ofNat, ← ofReal_log]
  have hhalf : (1 / 2 + T * I : ℂ) / 2 = 1 / 4 + (T : ℂ) / 2 * I := by ring
  have hsub : (1 / 2 + T * I : ℂ) - 1 = -1 / 2 + T * I := by ring
  rw [h2, riemannZetaArchLog, hhalf, hsub, riemannSiegelTheta_eq_im_logGamma_sub]
  simp only [sub_im, add_im, ofReal_im, sub_zero, log_im, arg_add_arg_eq_pi hT]
  simp only [mul_im, div_re, div_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im]
  norm_num
  ring

/-- **The exact formula `N(T) = ϑ(T)/π + 1 + S(T)`.** At every height `T > 0` at which `ζ` has
no zero `σ + iT` with `1/2 ≤ σ < 1`, the number of zeros of the completed zeta function with
`0 < Im ρ ≤ T`, counted with multiplicity, is `ϑ(T)/π + 1 + S(T)`, where `ϑ` is the
Riemann–Siegel theta function and `S` is Titchmarsh's argument of `ζ`. -/
theorem zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS {T : ℝ}
    (hT : 0 < T) (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    (riemannZetaData.zeroCountingFunction T : ℝ) =
      riemannSiegelTheta T / π + 1 + riemannZetaS T := by
  have hc := pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion hT.le
    havoid
  have hac := (isPiecewiseC1On_riemannZetaSPath T).absolutelyContinuousOnInterval
  have hu : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
  have hγU : ∀ t ∈ uIcc (0 : ℝ) 2, riemannZetaSPath T t ∈ archLogDomain := fun t ht ↦
    ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (half_le_re_riemannZetaSPath (hu ▸ ht).2),
      riemannZetaSPath_sub_one_mem_slitPlane hT.ne' t⟩
  have hne1 (t : ℝ) : riemannZetaSPath T t ≠ 1 := riemannZetaSPath_ne_one hT.ne' t
  have hζ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 2) : riemannZeta (riemannZetaSPath T t) ≠ 0 :=
    riemannZeta_riemannZetaSPath_ne_zero havoid (hu ▸ ht).2
  -- Along the path, `Ξ'/Ξ` is the derivative of the archimedean logarithm plus `ζ'/ζ`.
  have hsplit : EqOn (fun t ↦ deriv (riemannZetaSPath T) t •
        logDeriv zetaEntireCompletion (riemannZetaSPath T t))
      (fun t ↦ deriv (riemannZetaSPath T) t • deriv riemannZetaArchLog (riemannZetaSPath T t) +
        deriv (riemannZetaSPath T) t • logDeriv riemannZeta (riemannZetaSPath T t))
      (uIcc 0 2) := by
    intro t ht
    simp only
    rw [← smul_add, (hasDerivAt_riemannZetaArchLog (hγU t ht)).deriv,
      logDeriv_zetaEntireCompletion_eq_add_logDeriv_riemannZeta (ne_zero_of_re_pos (hγU t ht).1)
        (hne1 t) (hζ t ht)]
  have hint₁ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      deriv riemannZetaArchLog (riemannZetaSPath T t)) volume 0 2 :=
    hac.intervalIntegrable_deriv_smul_comp_of_mapsTo
      ((differentiableOn_riemannZetaArchLog.analyticOnNhd isOpen_archLogDomain).deriv.continuousOn)
      hγU
  have hint₂ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      logDeriv riemannZeta (riemannZetaSPath T t)) volume 0 2 :=
    hac.intervalIntegrable_deriv_smul_logDeriv (fun t _ ↦ analyticOn_riemannZeta _ (hne1 t)) hζ
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hint₁ hint₂,
    hac.integral_deriv_smul_deriv_comp_eq_sub isOpen_archLogDomain
      differentiableOn_riemannZetaArchLog hγU, riemannZetaSPath_two, riemannZetaSPath_zero,
    add_im, im_riemannZetaArchLog_sub hT] at hc
  rw [riemannZetaS_def]
  field_simp
  linarith

/-- At heights `T ≥ 2` avoiding the zero ordinates, `N(T)` differs from
`(T/2π) log (T/2πe)` by at most `2 + C log T` whenever `|S(T)| ≤ C log T`. -/
private theorem abs_zeroCountingFunction_sub_le_of_avoid {C T : ℝ}
    (hS : |riemannZetaS T| ≤ C * Real.log T) (hT : 2 ≤ T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    |(riemannZetaData.zeroCountingFunction T : ℝ) -
        T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))| ≤ 2 + C * Real.log T := by
  have hT0 : 0 < T := by linarith
  -- The Stirling expansion puts `ϑ(T)/π + 1` within `1/(πT) ≤ 1` of the main term plus `7/8`.
  have hθ : |riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) -
      7 / 8| ≤ 1 := by
    refine (abs_riemannSiegelTheta_div_pi_add_one_sub_sub_le hT0).trans ?_
    rw [div_le_one (by positivity : 0 < π * T)]
    nlinarith [Real.two_le_pi]
  rw [zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS hT0 havoid]
  have h := abs_add_three
    (riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8)
    (7 / 8) (riemannZetaS T)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)] at h
  refine le_of_eq_of_le (congrArg abs (by ring)) (h.trans (by linarith))

/-- The main term (t / 2π) log (t / 2πe) + 7/8 of the Riemann–von Mangoldt formula has
derivative (1 / 2π) log (x / 2π) at every x > 0. -/
theorem hasDerivAt_div_mul_log_div_add {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t / (2 * π) * Real.log (t / (2 * π * Real.exp 1)) + 7 / 8)
      (1 / (2 * π) * Real.log (x / (2 * π))) x := by
  have hden : 0 < 2 * π * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t / (2 * π)) (1 / (2 * π)) x :=
    (hasDerivAt_id x).div_const _
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / (2 * π * Real.exp 1)))
      (1 / x) x := by
    have h := ((hasDerivAt_id x).div_const (2 * π * Real.exp 1)).log
      (div_ne_zero hx.ne' hden.ne')
    refine h.congr_deriv ?_
    dsimp
    field_simp
  convert (h1.mul h2).add_const (7 / 8) using 1
  have he : Real.log (x / (2 * π * Real.exp 1)) = Real.log (x / (2 * π)) - 1 := by
    rw [← div_div, Real.log_div (div_ne_zero hx.ne' (by positivity)) (Real.exp_ne_zero _),
      Real.log_exp]
  rw [he]
  field_simp
  ring

/-- **The Riemann–von Mangoldt formula.** The number `N(T)` of zeros of the completed zeta
function `Λ` with `0 < Im ρ ≤ T`, counted with multiplicity, satisfies
`N(T) = (T/2π) log (T/2πe) + O(log T)` for every `T ≥ 2`, including heights at which `ζ` has a
zero. These zeros lie in the open critical strip, and the poles of `Λ` at `0` and `1` lie on the
excluded real axis. -/
theorem riemannVonMangoldt :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      |(riemannZetaData.zeroCountingFunction T : ℝ) -
          T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))| ≤ C * Real.log T := by
  obtain ⟨C, hC⟩ := exists_abs_riemannZetaS_le_mul_log
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M : ℝ → ℝ := fun x ↦ x / (2 * π) * Real.log (x / (2 * π * Real.exp 1))
  refine ⟨2 / Real.log 2 + C, fun T hT ↦ ?_⟩
  -- Reach `T` from the right through heights avoiding the zero ordinates, at which the count
  -- agrees with `N(T)`.
  have hcont : ContinuousAt (fun x ↦ |(riemannZetaData.zeroCountingFunction T : ℝ) - M x| -
      (2 + C * Real.log x)) T := by
    have hT0 : T ≠ 0 := by linarith
    simp only [M]
    fun_prop (disch := positivity)
  have hev : ∀ᶠ x in 𝓝[>] T, |(riemannZetaData.zeroCountingFunction T : ℝ) - M x| -
      (2 + C * Real.log x) ≤ 0 := by
    filter_upwards [nhdsWithin_mono T (fun x (hx : x ∈ Ioi T) ↦ (ne_of_gt hx : x ≠ T))
        (eventually_nhdsNE_forall_riemannZeta_ne_zero T),
      nhdsWithin_mono T Ioi_subset_Ici_self
        (riemannZetaData.eventuallyEq_zeroCountingFunction_nhdsGE T),
      self_mem_nhdsWithin] with x hxa hxN (hxT : T < x)
    have hx : 2 ≤ x := by linarith
    have havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + x * I) ≠ 0 :=
      fun σ hσ ↦ hxa σ ⟨by linarith [hσ.1], hσ.2⟩
    rw [sub_nonpos, ← hxN]
    exact abs_zeroCountingFunction_sub_le_of_avoid (hC x hx havoid) hx havoid
  have hle := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  rw [sub_nonpos] at hle
  refine hle.trans ?_
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  rw [add_mul, div_mul_eq_mul_div, add_le_add_iff_right, le_div_iff₀ hlog2]
  nlinarith

end TauCeti.LFunctions
