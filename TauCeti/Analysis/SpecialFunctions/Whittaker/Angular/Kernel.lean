/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized

/-!
# The angular Whittaker kernel

The differential expression in the time variable is an angular derivative of
the numerator of the kernel. This is the interior calculation in Appendix A of
Duke, Imamoglu, and Toth, *Geometric invariants for real quadratic fields*.
-/

public section

open Complex Filter Set

namespace TauCeti

private noncomputable def angularPhase (ε μ : ℂ) (t θ : ℝ) : ℂ :=
  exp (ε * I * ((t : ℂ) * (Real.cos θ : ℂ) + μ * (θ : ℂ)))

private noncomputable def angularArgument (t θ : ℝ) : ℂ :=
  ((2 * t * Real.sin θ : ℝ) : ℂ)

/-- The numerator of the angular Whittaker integrand. -/
noncomputable def whittakerAngularPrimitive (ε μ s : ℂ) (t θ : ℝ) : ℂ :=
  angularPhase ε μ t θ * whittakerM μ (s - 1 / 2) (angularArgument t θ)

/-- The angular Whittaker integrand with phase parameter ε. -/
noncomputable def whittakerAngularKernel (ε μ s : ℂ) (t θ : ℝ) : ℂ :=
  whittakerAngularPrimitive ε μ s t θ / (Real.sin θ : ℂ)

/-- The angular numerator as a product of the phase and the Whittaker function. -/
theorem whittakerAngularPrimitive_def (ε μ s : ℂ) (t θ : ℝ) :
    whittakerAngularPrimitive ε μ s t θ =
      exp (ε * I * ((t : ℂ) * (Real.cos θ : ℂ) + μ * (θ : ℂ))) *
        whittakerM μ (s - 1 / 2) ((2 * t * Real.sin θ : ℝ) : ℂ) := (rfl)

/-- The angular kernel is the numerator divided by the sine of the angle. -/
theorem whittakerAngularKernel_def (ε μ s : ℂ) (t θ : ℝ) :
    whittakerAngularKernel ε μ s t θ =
      whittakerAngularPrimitive ε μ s t θ / (Real.sin θ : ℂ) := (rfl)

private theorem angularArgument_mem_slitPlane {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Ioo 0 Real.pi) : angularArgument t θ ∈ slitPlane := by
  exact Complex.ofReal_mem_slitPlane.mpr
    (mul_pos (mul_pos (by norm_num) ht) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))

private theorem hasDerivAt_angularPhase_time (ε μ : ℂ) (t θ : ℝ) :
    HasDerivAt (fun v ↦ angularPhase ε μ v θ)
      (angularPhase ε μ t θ * (ε * I * (Real.cos θ : ℂ))) t := by
  have h := ((ofRealCLM.hasDerivAt (x := t)).mul_const (Real.cos θ : ℂ)).add_const (μ * θ)
  simpa [angularPhase] using (h.const_mul (ε * I)).cexp

private theorem hasDerivAt_angularArgument_time (t θ : ℝ) :
    HasDerivAt (fun v ↦ angularArgument v θ) (2 * (Real.sin θ : ℂ)) t := by
  have h := (((hasDerivAt_id t).const_mul 2).mul_const (Real.sin θ)).ofReal_comp
  simpa [angularArgument] using h

private theorem hasDerivAt_angularPhase_angle (ε μ : ℂ) (t θ : ℝ) :
    HasDerivAt (fun v ↦ angularPhase ε μ t v)
      (angularPhase ε μ t θ * (ε * I * (-(t * (Real.sin θ : ℂ)) + μ))) θ := by
  have h := ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul (t : ℂ)).add
    ((ofRealCLM.hasDerivAt (x := θ)).const_mul μ)
  simpa [angularPhase, mul_neg] using (h.const_mul (ε * I)).cexp

private theorem hasDerivAt_angularArgument_angle (t θ : ℝ) :
    HasDerivAt (fun v ↦ angularArgument t v) (2 * t * (Real.cos θ : ℂ)) θ := by
  simpa [angularArgument] using ((Real.hasDerivAt_sin θ).const_mul (2 * t)).ofReal_comp

private noncomputable def angularKernelDt (ε μ s : ℂ) (t θ : ℝ) : ℂ :=
  let W := whittakerM μ (s - 1 / 2)
  angularPhase ε μ t θ *
    (ε * I * (Real.cos θ : ℂ) * W (angularArgument t θ) +
      (2 * (Real.sin θ : ℂ)) * deriv W (angularArgument t θ)) / (Real.sin θ : ℂ)

private theorem hasDerivAt_whittakerAngularKernel {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun v ↦ whittakerAngularKernel ε μ s v θ) (angularKernelDt ε μ s t θ) t := by
  have hW := (differentiableAt_whittakerM μ (s - 1 / 2)
    (angularArgument_mem_slitPlane ht hθ)).hasDerivAt
  have h := ((hasDerivAt_angularPhase_time ε μ t θ).mul
    (hW.comp t (hasDerivAt_angularArgument_time t θ))).div_const (Real.sin θ : ℂ)
  convert h using 1
  · rfl
  · dsimp only [angularKernelDt, Function.comp_apply]
    ring

private theorem deriv_deriv_whittakerAngularKernel {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    let W := whittakerM μ (s - 1 / 2)
    let z := angularArgument t θ
    let a := ε * I * (Real.cos θ : ℂ)
    let b := 2 * (Real.sin θ : ℂ)
    deriv (deriv fun v ↦ whittakerAngularKernel ε μ s v θ) t =
      angularPhase ε μ t θ *
        (a ^ 2 * W z + 2 * a * b * deriv W z + b ^ 2 * deriv (deriv W) z) /
          (Real.sin θ : ℂ) := by
  dsimp only
  let W := whittakerM μ (s - 1 / 2)
  have hW : DifferentiableOn ℂ W slitPlane := fun z hz ↦
    (differentiableAt_whittakerM μ (s - 1 / 2) hz).differentiableWithinAt
  have hz := angularArgument_mem_slitPlane ht hθ
  have hWz : AnalyticAt ℂ W (angularArgument t θ) := hW.analyticAt (isOpen_slitPlane.mem_nhds hz)
  have ha := hasDerivAt_angularArgument_time t θ
  have h0 := hWz.differentiableAt.hasDerivAt.comp t ha
  have h1 := hWz.deriv.differentiableAt.hasDerivAt.comp t ha
  have h := ((hasDerivAt_angularPhase_time ε μ t θ).mul
    ((h0.const_mul (ε * I * (Real.cos θ : ℂ))).add
      (h1.const_mul (2 * (Real.sin θ : ℂ))))).div_const (Real.sin θ : ℂ)
  refine deriv_deriv_eq_of_hasDerivAt
    ((eventually_gt_nhds ht).mono fun v hv ↦ hasDerivAt_whittakerAngularKernel hv hθ) ?_
  convert h using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, W]
    ring

private theorem hasDerivAt_whittakerAngularPrimitive {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    let W := whittakerM μ (s - 1 / 2)
    let z := angularArgument t θ
    HasDerivAt (whittakerAngularPrimitive ε μ s t)
      (angularPhase ε μ t θ *
        (ε * I * (-(t * (Real.sin θ : ℂ)) + μ) * W z +
          (2 * t * (Real.cos θ : ℂ)) * deriv W z)) θ := by
  dsimp only
  have hW := (differentiableAt_whittakerM μ (s - 1 / 2)
    (angularArgument_mem_slitPlane ht hθ)).hasDerivAt
  have h := (hasDerivAt_angularPhase_angle ε μ t θ).mul
    (hW.comp θ (hasDerivAt_angularArgument_angle t θ))
  convert h using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

private theorem whittakerM_deriv_deriv_mul_sin {μ s : ℂ} {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    let W := whittakerM μ (s - 1 / 2)
    let z := angularArgument t θ
    let u : ℂ := Real.sin θ
    (2 * u) ^ 2 / u * deriv (deriv W) z =
      (u - 2 * μ / t + s * (s - 1) / ((t : ℂ) ^ 2 * u)) * W z := by
  dsimp only
  have hu : (Real.sin θ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hz : angularArgument t θ = 2 * (t : ℂ) * (Real.sin θ : ℂ) := by
    simp [angularArgument]
  have hW := whittakerM_ode μ (s - 1 / 2) (angularArgument_mem_slitPlane ht hθ)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hW
  rw [eq_neg_of_add_eq_zero_left hW, hz]
  field_simp [hu, ht₀]
  ring

/-- If ε² = 1 and t > 0, the Whittaker differential expression in time on (0, π)
is the angular derivative of the numerator scaled by 2εi/t. -/
theorem hasDerivAt_const_mul_whittakerAngularPrimitive {ε μ s : ℂ} {t θ : ℝ}
    (hε : ε ^ 2 = 1) (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun v ↦ (2 * ε * I / t) * whittakerAngularPrimitive ε μ s t v)
      (deriv (deriv fun v ↦ whittakerAngularKernel ε μ s v θ) t +
        (1 - s * (s - 1) / (t : ℂ) ^ 2) * whittakerAngularKernel ε μ s t θ) θ := by
  convert (hasDerivAt_whittakerAngularPrimitive (ε := ε) (μ := μ) (s := s) ht hθ).const_mul
    (2 * ε * I / t) using 1
  rw [deriv_deriv_whittakerAngularKernel ht hθ, whittakerAngularKernel_def]
  let W := whittakerM μ (s - 1 / 2)
  let a := ε * I
  let u : ℂ := Real.sin θ
  let v : ℂ := Real.cos θ
  let E := angularPhase ε μ t θ
  let z := angularArgument t θ
  have hu : u ≠ 0 := ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have ha : a ^ 2 = -1 := by
    dsimp only [a]
    rw [mul_pow, hε, I_sq, one_mul]
  have htrig : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hradial := whittakerM_deriv_deriv_mul_sin (μ := μ) (s := s) ht hθ
  have hcos : (a * v) ^ 2 + 1 = u ^ 2 := by
    rw [mul_pow, ha]
    linear_combination -htrig
  have hangle : a * (a * (-(t * u) + μ)) = t * u - μ := by
    calc
      _ = a ^ 2 * (-(t * u) + μ) := by ring
      _ = _ := by rw [ha]; ring
  have hcoeff :
    E * ((a * v) ^ 2 * W z + 2 * (a * v) * (2 * u) * deriv W z +
      (2 * u) ^ 2 * deriv (deriv W) z) / u +
        (1 - s * (s - 1) / (t : ℂ) ^ 2) * (E * W z / u) =
      (2 * ε * I / t) * (E * (a * (-(t * u) + μ) * W z + (2 * t * v) * deriv W z)) := by
    calc
      _ = E * (((a * v) ^ 2 + 1) / u * W z + 4 * a * v * deriv W z +
            ((2 * u) ^ 2 / u * deriv (deriv W) z -
              s * (s - 1) / ((t : ℂ) ^ 2 * u) * W z)) := by
        field_simp [hu, ht₀]
        ring
      _ = E * ((2 * u - 2 * μ / t) * W z + 4 * a * v * deriv W z) := by
        rw [hcos, hradial, pow_two u, mul_div_cancel_right₀ _ hu]
        ring
      _ = _ := by
        rw [show 2 * ε * I = 2 * a by dsimp [a]; ring]
        have h := congrArg (fun w : ℂ ↦ 2 * E * w * W z) hangle
        field_simp [ht₀]
        linear_combination -h
  rw [whittakerAngularPrimitive]
  exact hcoeff

end TauCeti
