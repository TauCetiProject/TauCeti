/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# The Hopf–Cole transform

The Hopf–Cole transform `Z = exp (λ h / κ)` turns the nonlinear equation

`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ζ`

with a forcing `ζ` into the linear heat equation

`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ζ`.

For a forcing that is a function the two equations are equivalent, point by point
(`TauCeti.deriv_exp_mul_div_eq_iff`). For a space-time white noise `ζ` the first equation is the
Kardar–Parisi–Zhang equation, in which the square `(∂_x h)²` has no classical meaning, and the
second equation is used to define its solutions, see `TauCeti.IsHopfColeSolution`.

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
  have hd : deriv (fun y ↦ lam / κ * h t y) = fun y ↦ lam / κ * deriv (h t) y :=
    funext fun _ ↦ deriv_const_mul_field _
  simp only [mul_div_right_comm lam]
  rw [deriv_exp_comp, deriv_deriv_exp_comp (hx.const_mul _) (hd ▸ hx'.const_mul _), hd,
    deriv_const_mul_field, deriv_const_mul_field, ← mul_assoc,
    ← mul_right_inj' (mul_ne_zero (exp_pos (lam / κ * h t x)).ne' (div_ne_zero hlam hκ))
      (b := deriv (fun s ↦ h s x) t)]
  refine Eq.congr_right ?_
  field_simp

end TauCeti
