/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Hopf–Cole transform

The Hopf–Cole transform `Z = exp (λ h / κ)` turns the nonlinear equation

`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ζ`

with a forcing `ζ` into the linear heat equation

`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ζ`.

For a forcing that is a function the two equations are equivalent, point by point
(`TauCeti.deriv_exp_mul_div_eq_iff`). For a space-time white noise `ζ` the first equation is the
Kardar–Parisi–Zhang equation, in which the square `(∂_x h)²` has no classical meaning, and the
second equation is used to define its solutions, see `TauCeti.IsLineHopfColeSolution`.

## Main results

* `TauCeti.deriv_exp_mul_div_eq_iff`: the equivalence of the two equations at a point.

## References

* L. Bertini, G. Giacomin, *Stochastic Burgers and KPZ equations from particle systems*,
  Comm. Math. Phys. 183 (1997), 571–607.
* G. Amir, I. Corwin, J. Quastel, *Probability distribution of the free energy of the continuum
  directed random polymer in 1+1 dimensions*, Comm. Pure Appl. Math. 64 (2011), arXiv:1003.0443,
  (1.1)–(1.6).
-/

public section

open Real

namespace TauCeti

/-- The derivative of `exp (c f)` is `c exp (c f) f'`. The function `f` need not be differentiable:
otherwise both sides are zero by convention. -/
private theorem deriv_exp_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ exp (c * f y)) x = c * exp (c * f x) * deriv f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : DifferentiableAt ℝ f x
  · rw [(hf.hasDerivAt.const_mul c).exp.deriv]
    ring
  · rw [deriv_zero_of_not_differentiableAt hf, mul_zero]
    refine deriv_zero_of_not_differentiableAt fun h ↦ hf ?_
    simpa [hc] using (h.log (exp_pos _).ne').const_mul c⁻¹

/-- The second derivative of `exp (c f)` is `c exp (c f) (f'' + c f'²)`. -/
private theorem deriv_deriv_exp_const_mul (c : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    deriv (deriv fun y ↦ exp (c * f y)) x =
      c * exp (c * f x) * (deriv (deriv f) x + c * deriv f x ^ 2) := by
  rw [funext (deriv_exp_const_mul c f)]
  refine (((hf.hasDerivAt.const_mul c).exp.const_mul c).fun_mul hf'.hasDerivAt).deriv.trans ?_
  ring

/-- **The Hopf–Cole transform.** Let `κ, λ ≠ 0`, and let `h(t, ·)` be twice differentiable at `x`.
Then `Z = exp (λ h / κ)` satisfies `∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ζ` at `(t, x)` if and only if
`h` satisfies `∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ζ` there, where `ζ` is the value of the
forcing at `(t, x)`. In time no differentiability is assumed. -/
theorem deriv_exp_mul_div_eq_iff {κ lam : ℝ} (hκ : κ ≠ 0) (hlam : lam ≠ 0) (σ ζ : ℝ)
    {h : ℝ → ℝ → ℝ} {t x : ℝ} (hx : DifferentiableAt ℝ (h t) x)
    (hx' : DifferentiableAt ℝ (deriv (h t)) x) :
    deriv (fun s ↦ exp (lam * h s x / κ)) t =
        κ / 2 * deriv (deriv fun y ↦ exp (lam * h t y / κ)) x +
          lam * σ / κ * exp (lam * h t x / κ) * ζ ↔
      deriv (fun s ↦ h s x) t =
        κ / 2 * deriv (deriv (h t)) x + lam / 2 * deriv (h t) x ^ 2 + σ * ζ := by
  simp only [mul_div_right_comm lam]
  rw [deriv_exp_const_mul, deriv_deriv_exp_const_mul _ hx hx',
    ← mul_right_inj' (mul_ne_zero (div_ne_zero hlam hκ) (exp_pos (lam / κ * h t x)).ne')
      (b := deriv (fun s ↦ h s x) t)]
  refine Eq.congr_right ?_
  field_simp

end TauCeti
