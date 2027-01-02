/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Laguerre.Measure

/-!
# Laguerre-type profiles

A Laguerre-type profile has the form `r ^ s * exp (-(κ * r)) * P (2 * κ * r)` for a real
polynomial `P`. The polynomial need not itself be a Laguerre polynomial.

* `laguerreProfile` and `laguerreProfile_apply` give the profile and its evaluation formula.
* `hasDerivAt_laguerreProfile` and `deriv_deriv_laguerreProfile` give its first and second
  derivatives on the positive half-line.
* `laguerreProfile_eq_zero_on_Ioi_iff` characterizes when the profile vanishes there.
* `integrableOn_laguerreProfile_sq` proves square integrability for `-1 / 2 < s` and `0 < κ`.
-/

public section

namespace TauCeti

open Set MeasureTheory Filter Polynomial

/-- The Laguerre-type profile `r ^ s * exp (-(κ * r)) * P (2 * κ * r)`. -/
noncomputable def laguerreProfile (s κ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  r ^ s * Real.exp (-(κ * r)) * P.eval (2 * κ * r)

/-- Evaluate a Laguerre-type profile by its defining formula. -/
theorem laguerreProfile_apply (s κ : ℝ) (P : ℝ[X]) (r : ℝ) :
    laguerreProfile s κ P r = r ^ s * Real.exp (-(κ * r)) * P.eval (2 * κ * r) := by
  unfold laguerreProfile; rfl

/-- The first derivative of a Laguerre-type profile on the positive half-line. -/
theorem hasDerivAt_laguerreProfile (s κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (laguerreProfile s κ P)
      (r ^ s * Real.exp (-(κ * r)) *
        ((s / r - κ) * P.eval (2 * κ * r) + 2 * κ * P.derivative.eval (2 * κ * r))) r := by
  have h₁ := Real.hasDerivAt_rpow_const (x := r) (p := s) (Or.inl hr.ne')
  have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-(κ * x)))
      (Real.exp (-(κ * r)) * (-κ)) r := by
    have := (((hasDerivAt_id r).const_mul κ).neg).exp
    simpa using this
  have h₃ : HasDerivAt (fun x : ℝ => P.eval (2 * κ * x))
      (P.derivative.eval (2 * κ * r) * (2 * κ)) r := by
    have hl : HasDerivAt (fun x : ℝ => 2 * κ * x) (2 * κ) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * κ)
    exact (P.hasDerivAt (2 * κ * r)).comp r hl
  have h := (h₁.mul h₂).mul h₃
  have hfun : laguerreProfile s κ P =
      fun x : ℝ => x ^ s * Real.exp (-(κ * x)) * P.eval (2 * κ * x) := by
    funext x
    exact laguerreProfile_apply s κ P x
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]; rw [Real.rpow_sub hr, Real.rpow_one]; field_simp; ring

/-- The second derivative of a Laguerre-type profile on the positive half-line. -/
theorem deriv_deriv_laguerreProfile (s κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (laguerreProfile s κ P)) r = r ^ s * Real.exp (-(κ * r)) *
        ((s * (s - 1) / r ^ 2 - 2 * s * κ / r + κ ^ 2) * P.eval (2 * κ * r) +
          4 * κ * (s / r - κ) * P.derivative.eval (2 * κ * r) +
          4 * κ ^ 2 * P.derivative.derivative.eval (2 * κ * r)) := by
  let g : ℝ → ℝ := fun x =>
    s * laguerreProfile (s - 1) κ P x - κ * laguerreProfile s κ P x +
      2 * κ * laguerreProfile s κ P.derivative x
  have hev : deriv (laguerreProfile s κ P) =ᶠ[nhds r] g := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_laguerreProfile s κ P hx0).deriv]; simp only [g, laguerreProfile_apply]
    rw [Real.rpow_sub hx0, Real.rpow_one]; field_simp
  rw [hev.deriv_eq]
  have d₁ := (hasDerivAt_laguerreProfile (s - 1) κ P hr).const_mul s
  have d₂ := (hasDerivAt_laguerreProfile s κ P hr).const_mul κ
  have d₃ := (hasDerivAt_laguerreProfile s κ P.derivative hr).const_mul (2 * κ)
  have d : HasDerivAt g _ r := (d₁.sub d₂).add d₃
  rw [d.deriv, Real.rpow_sub hr, Real.rpow_one]; field_simp; ring

/-- A Laguerre-type profile with nonzero decay rate vanishes on the positive half-line if and only
if its polynomial factor is zero. -/
theorem laguerreProfile_eq_zero_on_Ioi_iff {s κ : ℝ} (hκ : κ ≠ 0) {P : ℝ[X]} :
    (∀ r : ℝ, 0 < r → laguerreProfile s κ P r = 0) ↔ P = 0 := by
  constructor
  · intro h
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((fun r : ℝ => 2 * κ * r) '' Ioi 0).Infinite :=
      (Set.Ioi_infinite (0 : ℝ)).image
        (fun _ _ _ _ hxy => mul_left_cancel₀ (mul_ne_zero two_ne_zero hκ) hxy)
    refine hinf.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hr
    have hz := h r hr0
    rw [laguerreProfile_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (Real.rpow_pos_of_pos hr0 _).ne' (Real.exp_pos _).ne')
  · rintro rfl r _
    simp [laguerreProfile_apply]

/-- The Laguerre-type profiles with exponent greater than `-1 / 2` and positive decay rate are
square-integrable on the positive half-line. -/
theorem integrableOn_laguerreProfile_sq {s κ : ℝ} (hs : -1 / 2 < s) (hκ : 0 < κ)
    (P : ℝ[X]) : IntegrableOn (fun r => laguerreProfile s κ P r ^ 2) (Ioi 0) := by
  have hs' : -1 < 2 * s := by linarith [hs]
  have h := (Polynomial.integrable_laguerreMeasure_iff (α := 2 * s)).1
    (Polynomial.integrable_eval_laguerreMeasure hs' (P ^ 2))
  have hb : 0 < 2 * κ := by positivity
  have hc : IntegrableOn (fun r : ℝ =>
      ((2 * κ * r) ^ (2 * s) * Real.exp (-(2 * κ * r))) • (P ^ 2).eval (2 * κ * r))
      (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => (x ^ (2 * s) * Real.exp (-x)) • (P ^ 2).eval x) 0 hb).2
    simpa only [mul_zero] using h
  have hconst : IntegrableOn (fun r : ℝ => (2 * κ) ^ (-(2 * s)) *
      (((2 * κ * r) ^ (2 * s) * Real.exp (-(2 * κ * r))) • (P ^ 2).eval (2 * κ * r)))
      (Ioi 0) := Integrable.const_mul hc _
  refine hconst.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  simp only [smul_eq_mul, eval_pow, laguerreProfile_apply]
  rw [Real.mul_rpow hb.le hr0.le]
  have hcancel : (2 * κ) ^ (-(2 * s)) * (2 * κ) ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hsq : (r ^ s) ^ 2 = r ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; ring
  have hexp : Real.exp (-(κ * r)) ^ 2 = Real.exp (-(2 * κ * r)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [mul_pow, mul_pow, hsq, hexp]
  calc
    (2 * κ) ^ (-(2 * s)) * ((2 * κ) ^ (2 * s) * r ^ (2 * s) *
        Real.exp (-(2 * κ * r)) * P.eval (2 * κ * r) ^ 2)
      = ((2 * κ) ^ (-(2 * s)) * (2 * κ) ^ (2 * s)) *
        (r ^ (2 * s) * Real.exp (-(2 * κ * r)) * P.eval (2 * κ * r) ^ 2) := by ring
    _ = _ := by rw [hcancel, one_mul]

end TauCeti
