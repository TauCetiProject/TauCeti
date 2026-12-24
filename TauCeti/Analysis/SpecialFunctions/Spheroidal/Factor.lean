/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the endpoint weight in the angular spheroidal equation

On the open interval `(-1, 1)`, writing `w(x) = √(1 - x²)^m g(x)` removes the singular
potential of the spheroidal equation (DLMF 30.2.1). The resulting equation for `g` has
polynomial coefficients (G. Kristensson, *Second Order Differential Equations*, §8.6.2,
(8.19), p. 160). Its power series can therefore be studied without choosing a square root
in the complex plane.

* `TauCeti.spheroidal_factor_form` computes the differential expression in divergence form.
* `TauCeti.spheroidal_iff_factor` gives the equivalence of the two equations.
* `TauCeti.spheroidal_iff_factor_div` starts with a given angular function and removes its weight.
* `TauCeti.spheroidal_of_factor_re` produces an angular solution from the real part of
  a complex solution, as needed for the angular functions of DLMF §30.4.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

variable {x : ℝ}

private theorem hasDerivAt_spheroidalWeight (m : ℕ) (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t : ℝ => √(1 - t ^ 2) ^ m)
      (-(m : ℝ) * x / (1 - x ^ 2) * √(1 - x ^ 2) ^ m) x := by
  have hd := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hx.ne'
  cases m with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n =>
    refine (hd.fun_pow (n + 1)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ _ n]
    field_simp
    rw [Real.sq_sqrt hx.le]
    ring

/-- The flux has no denominator after the endpoint weight has been factored out. -/
theorem spheroidal_flux_factor_form (m : ℕ) {g : ℝ → ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hg : DifferentiableAt ℝ g x) :
    (1 - x ^ 2) * deriv (fun t => √(1 - t ^ 2) ^ m * g t) x =
      √(1 - x ^ 2) ^ m * ((1 - x ^ 2) * deriv g x - m * x * g x) := by
  have hp := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))
  rw [((hasDerivAt_spheroidalWeight m hp).fun_mul hg.hasDerivAt).deriv]
  field_simp
  ring

/-- Kristensson (8.19) in divergence form. The residual identity holds also at zeros of
the factor and for inhomogeneous equations. Only differentiability of `g` near `x` and
differentiability of its derivative at `x` are needed. -/
theorem spheroidal_factor_form (m : ℕ) (lam c2 : ℝ) {g : ℝ → ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    let w := fun t => √(1 - t ^ 2) ^ m * g t
    deriv (fun t => (1 - t ^ 2) * deriv w t) x +
        (lam + c2 * (1 - x ^ 2) - (m : ℝ) ^ 2 / (1 - x ^ 2)) * w x =
      √(1 - x ^ 2) ^ m * ((1 - x ^ 2) * deriv (deriv g) x -
        2 * (m + 1) * x * deriv g x + (lam - m * (m + 1) + c2 * (1 - x ^ 2)) * g x) := by
  intro w
  have hflux : (fun t => (1 - t ^ 2) * deriv w t) =ᶠ[𝓝 x]
      fun t => √(1 - t ^ 2) ^ m * ((1 - t ^ 2) * deriv g t - m * t * g t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, hg] with t ht hgt
    exact spheroidal_flux_factor_form m ht hgt
  have hp := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))
  have h₁ := ((hasDerivAt_pow 2 x).const_sub 1).fun_mul hg'.hasDerivAt
  have h₂ := ((hasDerivAt_id' x).const_mul (m : ℝ)).fun_mul hg.self_of_nhds.hasDerivAt
  rw [hflux.deriv_eq, ((hasDerivAt_spheroidalWeight m hp).fun_mul (h₁.fun_sub h₂)).deriv]
  dsimp only [w]
  field_simp
  ring

/-- On the angular interval the spheroidal equation for the weighted function is
equivalent to the factor equation, for either sign of the parameter `c2`. -/
theorem spheroidal_iff_factor (m : ℕ) (lam c2 : ℝ) {g : ℝ → ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    let w := fun t => √(1 - t ^ 2) ^ m * g t
    deriv (fun t => (1 - t ^ 2) * deriv w t) x +
        (lam + c2 * (1 - x ^ 2) - (m : ℝ) ^ 2 / (1 - x ^ 2)) * w x = 0 ↔
      (1 - x ^ 2) * deriv (deriv g) x - 2 * (m + 1) * x * deriv g x +
        (lam - m * (m + 1) + c2 * (1 - x ^ 2)) * g x = 0 := by
  have hp := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))
  dsimp only
  rw [spheroidal_factor_form m lam c2 hx hg hg', mul_eq_zero,
    or_iff_right (pow_ne_zero m (Real.sqrt_pos.mpr hp).ne')]

/-- The inverse substitution for a given twice differentiable angular function. Division
by the weight is local to the open interval, so no endpoint values of `w` are prescribed. -/
theorem spheroidal_iff_factor_div (m : ℕ) (lam c2 : ℝ) {w : ℝ → ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hw : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ w t)
    (hw' : DifferentiableAt ℝ (deriv w) x) :
    let g := fun t => w t / √(1 - t ^ 2) ^ m
    deriv (fun t => (1 - t ^ 2) * deriv w t) x +
        (lam + c2 * (1 - x ^ 2) - (m : ℝ) ^ 2 / (1 - x ^ 2)) * w x = 0 ↔
      (1 - x ^ 2) * deriv (deriv g) x - 2 * (m + 1) * x * deriv g x +
        (lam - m * (m + 1) + c2 * (1 - x ^ 2)) * g x = 0 := by
  intro g
  let a := fun t : ℝ => √(1 - t ^ 2) ^ m
  have hp := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx))
  have ha : ContDiffAt ℝ 2 a x :=
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hp.ne').pow m
  have hne : a x ≠ 0 := pow_ne_zero m (Real.sqrt_pos.mpr hp).ne'
  have hn := ha.continuousAt.eventually_ne hne
  have hd : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ a t :=
    (ha.eventually (by simp)).mono fun _ ht => ht.differentiableAt (by simp)
  have hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t := by
    filter_upwards [hw, hd, hn] with t ht ht' ht₀ using ht.div ht' ht₀
  have hquot : deriv g =ᶠ[𝓝 x] fun t =>
      (deriv w t * a t - w t * deriv a t) / a t ^ 2 := by
    filter_upwards [hw, hd, hn] with t ht ht' ht₀ using deriv_fun_div ht ht' ht₀
  have ha' := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' : DifferentiableAt ℝ (deriv g) x :=
    (((hw'.mul hd.self_of_nhds).sub (hw.self_of_nhds.mul ha')).div
      (hd.self_of_nhds.pow 2) (pow_ne_zero 2 hne)).congr_of_eventuallyEq hquot
  have heq : (fun t => a t * g t) =ᶠ[𝓝 x] w :=
    hn.mono fun _ ht => mul_div_cancel₀ _ ht
  have hflux : (fun t => (1 - t ^ 2) * deriv (fun y => a y * g y) t) =ᶠ[𝓝 x]
      fun t => (1 - t ^ 2) * deriv w t :=
    heq.deriv.mono fun t ht => congrArg ((1 - t ^ 2) * ·) ht
  rw [← hflux.deriv_eq, ← heq.eq_of_nhds]
  exact spheroidal_iff_factor m lam c2 hx hg hg'

/-- A complex solution of the factor equation with real parameters yields a real angular
solution by restriction, taking the real part and restoring the endpoint weight. -/
theorem spheroidal_of_factor_re {m : ℕ} {lam c2 : ℝ} {g : ℂ → ℂ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hg : AnalyticAt ℂ g x)
    (he : (1 - (x : ℂ) ^ 2) * deriv (deriv g) x - 2 * (m + 1) * (x : ℂ) * deriv g x +
      ((lam : ℂ) - m * (m + 1) + c2 * (1 - (x : ℂ) ^ 2)) * g x = 0) :
    let w := fun t : ℝ => √(1 - t ^ 2) ^ m * (g t).re
    deriv (fun t => (1 - t ^ 2) * deriv w t) x +
      (lam + c2 * (1 - x ^ 2) - (m : ℝ) ^ 2 / (1 - x ^ 2)) * w x = 0 := by
  have hd : ∀ᶠ t : ℝ in 𝓝 x, HasDerivAt (fun y : ℝ => (g y).re) (deriv g t).re t := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hg.eventually_analyticAt]
      with t ht using ht.differentiableAt.hasDerivAt.real_of_complex
  have heq : deriv (fun y : ℝ => (g y).re) =ᶠ[𝓝 x] fun t => (deriv g t).re :=
    hd.mono fun _ h => h.deriv
  have hd₂ := hg.deriv.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq heq
  apply (spheroidal_iff_factor m lam c2 hx (hd.mono fun _ h => h.differentiableAt)
    hd₂.differentiableAt).mpr
  rw [hd₂.deriv, heq.eq_of_nhds]
  simpa [Complex.mul_re, Complex.mul_im, pow_two] using congrArg Complex.re he

end TauCeti
