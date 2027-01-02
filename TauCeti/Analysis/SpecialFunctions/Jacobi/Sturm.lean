/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Sturm comparison for the zeros of the Jacobi polynomials

In the variable `θ`, `x = cos θ`, the Jacobi equation has a normal form without a first-order term:
the function `u θ = sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) * Pₙ^{(α,β)} (cos θ)`
solves `u'' + Q u = 0` on `(0, π)` with
`Q θ = (n + (α + β + 1) / 2)² + (1/4 - α²) / (4 sin² (θ / 2)) + (1/4 - β²) / (4 cos² (θ / 2))`.
Sturm's comparison theorem with a sine then gives a zero in every interval `(s, t)` on which
`Q > (π / (t - s))²`. Away from the end points this bounds the gaps between the zeros, in the
angle `θ`, by a multiple of `1 / n`.

## Main results

* `Polynomial.hasDerivAt_sin_rpow_mul_cos_rpow_mul_eval_cos` and
  `Polynomial.hasDerivAt_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi`: the function `u` is twice
  differentiable where `sin θ ≠ 0`, with its first derivative and, by the Jacobi equation, its
  second.
* `Polynomial.deriv_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi`: the normal form of the Jacobi
  equation in the angle.
* `Polynomial.exists_mem_Ioo_eval_cos_jacobi_eq_zero`: a zero of `θ ↦ Pₙ^{(α,β)} (cos θ)` in every
  interval on which the coefficient of the normal form exceeds `(π / (t - s))²`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 4th ed., 1975, (4.24.2) for
  the normal form and §6.3 for its use with Sturm's comparison theorem.
-/

public section

open Real Set Topology

namespace Polynomial

/-! ### The normal form of the Jacobi equation -/

/-- The weight `sin (θ / 2) ^ a * cos (θ / 2) ^ b` has logarithmic derivative
`a / 2 * cot (θ / 2) - b / 2 * tan (θ / 2)`. -/
private theorem hasDerivAt_sin_rpow_mul_cos_rpow (a b : ℝ) {θ : ℝ} (hS : sin (θ / 2) ≠ 0)
    (hC : cos (θ / 2) ≠ 0) :
    HasDerivAt (fun θ ↦ sin (θ / 2) ^ a * cos (θ / 2) ^ b)
      (sin (θ / 2) ^ a * cos (θ / 2) ^ b *
        (a / 2 * (cos (θ / 2) / sin (θ / 2)) - b / 2 * (sin (θ / 2) / cos (θ / 2)))) θ := by
  have h2 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  convert ((h2.sin.rpow_const (p := a) (Or.inl hS)).mul
    (h2.cos.rpow_const (p := b) (Or.inl hC))) using 1
  rw [rpow_sub_one hS, rpow_sub_one hC]
  field_simp
  ring

/-- The second derivative of the normal form of `θ ↦ Pₙ^{(α,β)} (cos θ)`, by the Jacobi equation. -/
private theorem hasDerivAt_deriv_normalForm (α β : ℝ) (n : ℕ) {θ : ℝ} (hS : sin (θ / 2) ≠ 0)
    (hC : cos (θ / 2) ≠ 0) :
    HasDerivAt (fun θ ↦ sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
        (((α + 1 / 2) / 2 * (cos (θ / 2) / sin (θ / 2)) -
          (β + 1 / 2) / 2 * (sin (θ / 2) / cos (θ / 2))) * (jacobi α β n).eval (cos θ) -
          sin θ * (derivative (jacobi α β n)).eval (cos θ)))
      (-(((n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * sin (θ / 2) ^ 2) +
          (1 / 4 - β ^ 2) / (4 * cos (θ / 2) ^ 2)) *
        (sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
          (jacobi α β n).eval (cos θ)))) θ := by
  have h2 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have h1 := sin_sq_add_cos_sq (θ / 2)
  have hcot : HasDerivAt (fun θ ↦ cos (θ / 2) / sin (θ / 2)) (-(1 / 2) * (sin (θ / 2))⁻¹ ^ 2) θ :=
    (h2.cos.fun_div h2.sin hS).congr_deriv (by field_simp; linarith)
  have htan : HasDerivAt (fun θ ↦ sin (θ / 2) / cos (θ / 2)) (1 / 2 * (cos (θ / 2))⁻¹ ^ 2) θ :=
    (h2.sin.fun_div h2.cos hC).congr_deriv (by field_simp; linarith)
  have hp (q : ℝ[X]) : HasDerivAt (fun θ ↦ q.eval (cos θ))
      ((derivative q).eval (cos θ) * -sin θ) θ :=
    (Polynomial.hasDerivAt q (cos θ)).comp θ (hasDerivAt_cos θ)
  refine ((hasDerivAt_sin_rpow_mul_cos_rpow (α + 1 / 2) (β + 1 / 2) hS hC).fun_mul
    ((((hcot.const_mul ((α + 1 / 2) / 2)).fun_sub
      (htan.const_mul ((β + 1 / 2) / 2))).fun_mul (hp _)).fun_sub
      ((hasDerivAt_sin θ).fun_mul (hp _)))).congr_deriv ?_
  have hode := congrArg (eval (cos θ)) (one_sub_X_sq_mul_derivative_derivative_jacobi α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] at hode
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ _ two_ne_zero]
  -- The products of `cot (θ / 2)`, `tan (θ / 2)` and `sin θ` that occur.
  have hc : (cos (θ / 2) / sin (θ / 2)) ^ 2 = (sin (θ / 2))⁻¹ ^ 2 - 1 := by
    field_simp; linarith
  have ht : (sin (θ / 2) / cos (θ / 2)) ^ 2 = (cos (θ / 2))⁻¹ ^ 2 - 1 := by
    field_simp; linarith
  have hct : cos (θ / 2) / sin (θ / 2) * (sin (θ / 2) / cos (θ / 2)) = 1 := by field_simp
  have hcs : cos (θ / 2) / sin (θ / 2) * sin θ = 1 + cos θ := by
    rw [hcos, hsin]; field_simp; linarith
  have hts : sin (θ / 2) / cos (θ / 2) * sin θ = 1 - cos θ := by
    rw [hcos, hsin]; field_simp; ring
  have hs := sin_sq_add_cos_sq θ
  generalize cos (θ / 2) / sin (θ / 2) = c at *
  generalize sin (θ / 2) / cos (θ / 2) = t at *
  generalize sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) = w at *
  generalize (jacobi α β n).eval (cos θ) = P at *
  generalize (derivative (jacobi α β n)).eval (cos θ) = P' at *
  generalize (derivative (derivative (jacobi α β n))).eval (cos θ) = P'' at *
  linear_combination w * (hode + (α + 1 / 2) ^ 2 / 4 * P * hc + (β + 1 / 2) ^ 2 / 4 * P * ht -
    (α + 1 / 2) * (β + 1 / 2) / 2 * P * hct - (α + 1 / 2) * P' * hcs + (β + 1 / 2) * P' * hts +
    P'' * hs)

/-- **The first derivative of a weighted polynomial in the angle.** Where `sin θ ≠ 0`, in particular
on `(0, π)`, the function `θ ↦ sin (θ / 2) ^ a * cos (θ / 2) ^ b * p (cos θ)` is differentiable, for
all real exponents `a`, `b` and every polynomial `p`. For `a = α + 1 / 2`, `b = β + 1 / 2` and
`p = Pₙ^{(α,β)}` it is the normal form of the Jacobi polynomial. -/
theorem hasDerivAt_sin_rpow_mul_cos_rpow_mul_eval_cos (a b : ℝ) (p : ℝ[X]) {θ : ℝ}
    (hθ : sin θ ≠ 0) :
    HasDerivAt (fun θ ↦ sin (θ / 2) ^ a * cos (θ / 2) ^ b * p.eval (cos θ))
      (sin (θ / 2) ^ a * cos (θ / 2) ^ b *
        ((a / 2 * (cos (θ / 2) / sin (θ / 2)) - b / 2 * (sin (θ / 2) / cos (θ / 2))) *
          p.eval (cos θ) - sin θ * (derivative p).eval (cos θ))) θ := by
  obtain ⟨hS, hC⟩ := TauCeti.sin_ne_zero_iff_sin_half_ne_zero_and_cos_half_ne_zero.1 hθ
  refine ((hasDerivAt_sin_rpow_mul_cos_rpow a b hS hC).fun_mul
    ((Polynomial.hasDerivAt p (cos θ)).comp θ (hasDerivAt_cos θ))).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- Where `sin θ ≠ 0` the first derivative of the normal form is the function that
`hasDerivAt_deriv_normalForm` differentiates. -/
private theorem deriv_normalForm_eventuallyEq (a b : ℝ) (p : ℝ[X]) {θ : ℝ} (hθ : sin θ ≠ 0) :
    deriv (fun θ ↦ sin (θ / 2) ^ a * cos (θ / 2) ^ b * p.eval (cos θ)) =ᶠ[𝓝 θ] fun θ ↦
      sin (θ / 2) ^ a * cos (θ / 2) ^ b *
        ((a / 2 * (cos (θ / 2) / sin (θ / 2)) - b / 2 * (sin (θ / 2) / cos (θ / 2))) *
          p.eval (cos θ) - sin θ * (derivative p).eval (cos θ)) := by
  filter_upwards [continuous_sin.continuousAt.eventually_ne hθ] with τ hτ
  exact (hasDerivAt_sin_rpow_mul_cos_rpow_mul_eval_cos a b p hτ).deriv

/-- **The normal form of the Jacobi equation in the angle, with differentiability** (Szegő,
(4.24.2)): where `sin θ ≠ 0`, the derivative of
`u θ = sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) * Pₙ^{(α,β)} (cos θ)` is differentiable
with derivative `-Q θ * u θ`, where
`Q θ = (n + (α + β + 1) / 2)² + (1/4 - α²) / (4 sin² (θ / 2)) + (1/4 - β²) / (4 cos² (θ / 2))`. -/
theorem hasDerivAt_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi (α β : ℝ) (n : ℕ)
    {θ : ℝ} (hθ : sin θ ≠ 0) :
    HasDerivAt (deriv fun θ ↦ sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
        (jacobi α β n).eval (cos θ))
      (-(((n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * sin (θ / 2) ^ 2) +
          (1 / 4 - β ^ 2) / (4 * cos (θ / 2) ^ 2)) *
        (sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
          (jacobi α β n).eval (cos θ)))) θ :=
  have h := TauCeti.sin_ne_zero_iff_sin_half_ne_zero_and_cos_half_ne_zero.1 hθ
  (hasDerivAt_deriv_normalForm α β n h.1 h.2).congr_of_eventuallyEq
    (deriv_normalForm_eventuallyEq _ _ _ hθ)

/-- **The normal form of the Jacobi equation in the angle** (Szegő, (4.24.2)): where
`sin θ ≠ 0`, in particular on `(0, π)`, the function
`u θ = sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) * Pₙ^{(α,β)} (cos θ)`
satisfies `u'' + Q u = 0`, where
`Q θ = (n + (α + β + 1) / 2)² + (1/4 - α²) / (4 sin² (θ / 2)) + (1/4 - β²) / (4 cos² (θ / 2))`.
All real parameters `α` and `β` are allowed. -/
theorem deriv_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi (α β : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : sin θ ≠ 0) :
    deriv (deriv fun θ ↦ sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
        (jacobi α β n).eval (cos θ)) θ =
      -(((n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * sin (θ / 2) ^ 2) +
          (1 / 4 - β ^ 2) / (4 * cos (θ / 2) ^ 2)) *
        (sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
          (jacobi α β n).eval (cos θ))) :=
  (hasDerivAt_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi α β n hθ).deriv

/-- **Sturm's comparison theorem for the zeros of the Jacobi polynomials.** Let `[s, t]` be a
subinterval of `(0, π)`. If on `(s, t)` the coefficient of the normal form of the Jacobi equation
is larger than `(π / (t - s))²`, then `θ ↦ Pₙ^{(α,β)} (cos θ)` has a zero in `(s, t)`.

Equality is not enough: for `α = β = 1/2` the coefficient is the constant `(n + 1)²`, and the zeros
are the points `k π / (n + 1)`, so there is none between two consecutive ones. -/
theorem exists_mem_Ioo_eval_cos_jacobi_eq_zero (α β : ℝ) (n : ℕ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < π)
    (hQ : ∀ θ ∈ Ioo s t, (π / (t - s)) ^ 2 <
      (n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * sin (θ / 2) ^ 2) +
        (1 / 4 - β ^ 2) / (4 * cos (θ / 2) ^ 2)) :
    ∃ θ ∈ Ioo s t, (jacobi α β n).eval (cos θ) = 0 := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hsub {θ : ℝ} (hθ : θ ∈ Icc s t) : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (hs.trans_le hθ.1) (hθ.2.trans_lt ht)).ne'
  -- The comparison function is `sin (m (θ - s))` with `m = π / (t - s)`.
  set m := π / (t - s)
  have hmt : m * (t - s) = π := div_mul_cancel₀ _ hts.ne'
  have hlin (θ : ℝ) : HasDerivAt (fun θ ↦ m * (θ - s)) m θ := by
    simpa using ((hasDerivAt_id θ).sub_const s).const_mul m
  have hd (θ : ℝ) : HasDerivAt (fun θ ↦ sin (m * (θ - s))) (cos (m * (θ - s)) * m) θ :=
    (hlin θ).sin
  have hd' : deriv (fun θ ↦ sin (m * (θ - s))) = fun θ ↦ cos (m * (θ - s)) * m :=
    _root_.funext fun θ ↦ (hd θ).deriv
  have hdd (θ : ℝ) :
      HasDerivAt (fun θ ↦ cos (m * (θ - s)) * m) (-sin (m * (θ - s)) * m * m) θ :=
    (hlin θ).cos.mul_const m
  obtain ⟨θ, hθ, h0⟩ := TauCeti.exists_mem_Ioo_eq_zero_of_sturmLiouville_of_lt (p := fun _ ↦ 1)
    (p' := fun _ ↦ 0) (q₁ := fun _ ↦ m ^ 2)
    (q₂ := fun θ ↦ (n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * sin (θ / 2) ^ 2) +
        (1 / 4 - β ^ 2) / (4 * cos (θ / 2) ^ 2))
    (u := fun θ ↦ sin (m * (θ - s)))
    (v := fun θ ↦ sin (θ / 2) ^ (α + 1 / 2) * cos (θ / 2) ^ (β + 1 / 2) *
        (jacobi α β n).eval (cos θ)) hst
    (fun θ _ ↦ hasDerivAt_const θ 1) (fun _ _ ↦ one_pos) (fun θ _ ↦ (hd θ).differentiableAt)
    (fun θ _ ↦ by rw [hd']; exact (hdd θ).differentiableAt)
    (fun θ hθ ↦ (hasDerivAt_sin_rpow_mul_cos_rpow_mul_eval_cos _ _ _
      (hsub hθ)).differentiableAt)
    (fun θ hθ ↦ (hasDerivAt_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi α β n
      (hsub hθ)).differentiableAt)
    (fun θ _ ↦ by rw [hd', (hdd θ).deriv]; ring)
    (fun θ hθ ↦ by
      rw [deriv_deriv_sin_rpow_mul_cos_rpow_mul_eval_cos_jacobi α β n (hsub hθ)]; ring)
    (fun θ hθ ↦ (hQ θ hθ).le)
    ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, hQ _ ⟨by linarith, by linarith⟩⟩
    (by simp) (by simp [hmt])
    (fun θ hθ ↦ (sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (sub_pos.2 hθ.1))
      (hmt ▸ by have := hθ.2; gcongr)).ne')
  have hS := sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.1, hθ.2])
  have hC := cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact ⟨θ, hθ, (mul_eq_zero.1 h0).resolve_left
    (mul_pos (rpow_pos_of_pos hS _) (rpow_pos_of_pos hC _)).ne'⟩

end Polynomial
