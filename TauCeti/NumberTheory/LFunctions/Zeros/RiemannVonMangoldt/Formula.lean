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
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Backlund
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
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
reached from the right: the ordinates of the zeros in a bounded window are finite, and `N` is
right-continuous.

## Main results

* `TauCeti.LFunctions.zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS`:
  `N(T) = ϑ(T)/π + 1 + S(T)` at every height `T > 0` avoiding the ordinates of zeros of `ζ`.
* `TauCeti.LFunctions.eventually_nhdsNE_forall_riemannZeta_ne_zero`: every height has a punctured
  neighbourhood containing no ordinate of a zero of `ζ` in the critical strip `0 < Re s < 1`.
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

/-- Off its zeros and poles in the right half-plane, the logarithmic derivative of the entire
completion of zeta splits into those of `s (s - 1)`, of `Γℝ` and of `ζ`. -/
private theorem logDeriv_zetaEntireCompletion_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + (digamma (s / 2) / 2 - (Real.log π : ℂ) / 2) +
        logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hΛ : completedRiemannZeta s ≠ 0 := by
    intro h
    exact hζ (by rw [riemannZeta_def_of_ne_zero hs0, h, zero_div])
  have heq : zetaEntireCompletion =ᶠ[𝓝 s] fun z ↦ z * (z - 1) * completedRiemannZeta z := by
    filter_upwards [eventually_ne_nhds hs0, eventually_ne_nhds hs1] with z h0 h1
    exact zetaEntireCompletion_eq_mul h0 h1
  have hpoly : logDeriv (fun z : ℂ ↦ z * (z - 1)) s = s⁻¹ + (s - 1)⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ ↦ z * (z - 1)) (1 * (s - 1) + s * 1) s :=
      (hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)
    rw [logDeriv_apply, hd.deriv]
    field_simp
  have hpoles : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn
    have h := congrArg re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at h
    linarith [n.cast_nonneg (α := ℝ)]
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1)) (g := completedRiemannZeta) s
      (mul_ne_zero hs0 hsub) hΛ (by fun_prop) (differentiableAt_completedZeta hs0 hs1), hpoly,
    logDeriv_riemannZeta_eq_completedRiemannZeta_sub_Gammaℝ hs0 hs1 hζ,
    Complex.logDeriv_Gammaℝ hpoles]
  ring

/-- For `T > 0`, `arg (1/2 + iT) + arg (-1/2 + iT) = π`. -/
private theorem arg_add_arg_eq_pi {T : ℝ} (hT : 0 < T) :
    arg (1 / 2 + T * I) + arg (-1 / 2 + T * I) = π := by
  set z : ℂ := 1 / 2 + T * I
  have hz : -1 / 2 + T * I = -conj z := by
    simp only [z, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
    ring
  have him : (conj z).im < 0 := by simp [z, hT]
  have hpi : arg z ≠ π := fun h ↦ by
    have := (arg_eq_pi_iff.mp h).1
    simp [z] at this
    linarith
  rw [hz, arg_neg_eq_arg_add_pi_of_im_neg him, arg_conj]
  split_ifs with h
  · exact absurd h hpi
  · ring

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
  rw [h2, sub_im, ofReal_im, sub_zero, riemannZetaArchLog, hhalf, hsub, add_im, sub_im, add_im,
    log_im, log_im, riemannSiegelTheta_eq_im_logGamma_sub, arg_add_arg_eq_pi hT]
  simp only [mul_im, div_re, div_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im]
  norm_num
  ring

private theorem riemannZetaSPath_mem_archLogDomain {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 2) :
    riemannZetaSPath T t ∈ archLogDomain := by
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h]
    refine ⟨by simp, mem_slitPlane_iff.mpr (Or.inl (by simp))⟩
  · rw [riemannZetaSPath_of_one_le h]
    refine ⟨by simp; linarith [ht.2], mem_slitPlane_iff.mpr (Or.inr (by simp [hT.ne']))⟩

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
    riemannZetaSPath_mem_archLogDomain hT (hu ▸ ht)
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
      logDeriv_zetaEntireCompletion_eq (hγU t ht).1 (hne1 t) (hζ t ht)]
  have hint₁ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      deriv riemannZetaArchLog (riemannZetaSPath T t)) volume 0 2 :=
    hac.intervalIntegrable_deriv_smul_comp_of_mapsTo
      ((differentiableOn_riemannZetaArchLog.analyticOnNhd isOpen_archLogDomain).deriv.continuousOn)
      hγU
  have hint₂ : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      logDeriv riemannZeta (riemannZetaSPath T t)) volume 0 2 := by
    refine hac.intervalIntegrable_deriv_smul_comp ?_
    rintro _ ⟨t, ht, rfl⟩
    have ha : AnalyticAt ℂ riemannZeta (riemannZetaSPath T t) :=
      DifferentiableOn.analyticAt (s := {s | s ≠ 1}) (fun z hz ↦
        (differentiableAt_riemannZeta hz).differentiableWithinAt)
        (isOpen_ne.mem_nhds (hne1 t))
    exact (ha.logDeriv (hζ t ht)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hint₁ hint₂,
    hac.integral_deriv_smul_deriv_comp_eq_sub isOpen_archLogDomain
      differentiableOn_riemannZetaArchLog hγU, riemannZetaSPath_two, riemannZetaSPath_zero,
    add_im, im_riemannZetaArchLog_sub hT] at hc
  rw [riemannZetaS_def]
  field_simp
  linarith

/-- **Discreteness of the zero ordinates.** Every height `T` has a punctured neighbourhood of
heights `x` at which `ζ` has no zero `σ + ix` in the critical strip `0 < σ < 1`. -/
theorem eventually_nhdsNE_forall_riemannZeta_ne_zero (T : ℝ) :
    ∀ᶠ x : ℝ in 𝓝[≠] T, ∀ σ ∈ Ioo (0 : ℝ) 1, riemannZeta (σ + x * I) ≠ 0 := by
  set R : Set ℂ := Icc 0 1 ×ℂ Icc (T - 1) (T + 1)
  have hfin := zeroCount_support_finite_of_subset_reProdIm_Icc (f := completedRiemannZeta)
    (U := univ) (subset_univ R) (subset_refl R)
  set O : Set ℝ := im '' (R ∩ Function.support
    fun z ↦ (MeromorphicOn.divisor completedRiemannZeta univ z).toNat) \ {T}
  have hO : IsClosed O := ((hfin.image im).sdiff).isClosed
  have hTO : T ∉ O := fun h ↦ h.2 rfl
  have hIoo : Ioo (T - 1) (T + 1) ∈ 𝓝[≠] T :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [nhdsWithin_le_nhds (hO.isOpen_compl.mem_nhds hTO), hIoo,
    self_mem_nhdsWithin] with x hxO hx hxT σ hσ hz
  refine hxO ⟨⟨σ + x * I, ⟨?_, ?_⟩, by simp⟩, hxT⟩
  · simp only [R, mem_reProdIm, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero, add_im, zero_add, mem_Icc, mul_im, ofReal_im]
    exact ⟨⟨hσ.1.le, hσ.2.le⟩, hx.1.le, hx.2.le⟩
  · have hpos : 0 < MeromorphicOn.divisor completedRiemannZeta univ (σ + x * I) :=
      zero_lt_divisor_completedRiemannZeta_iff_mem_Ioo.mpr ⟨hz, by simpa using hσ⟩
    simp only [Function.mem_support, ne_eq, Int.toNat_eq_zero, not_le]
    exact hpos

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
    rw [riemannSiegelTheta_div_pi_add_one_sub_sub_eq, abs_div, abs_of_pos Real.pi_pos,
      div_le_one Real.pi_pos]
    refine (abs_riemannSiegelTheta_sub_le hT0).trans ?_
    rw [div_le_iff₀ hT0]
    nlinarith [Real.two_le_pi]
  rw [zeroCountingFunction_eq_riemannSiegelTheta_div_pi_add_one_add_riemannZetaS hT0 havoid]
  have h := abs_add_three
    (riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8)
    (7 / 8) (riemannZetaS T)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)] at h
  refine le_of_eq_of_le (congrArg abs (by ring)) (h.trans (by linarith))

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
