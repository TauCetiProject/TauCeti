/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic functions on a disc that are homogeneous under rotations

Let `f` be holomorphic on the disc `B(0, r)` and suppose that `f (e^{iθ} z) = e^{ilθ} f z` for all
real `θ` and all `z` in the disc, for some real number `l`. Comparing Taylor coefficients at `0`,
`(e^{ijθ} - e^{ilθ}) f^{(j)}(0) = 0`, so only the coefficient of degree `l` survives: `f` is a
multiple of `z ^ l` if `l` is a natural number, and `f = 0` on the disc otherwise.

These are the weight spaces of the circle acting on holomorphic functions of the disc by rotation.

## Main statements

* `TauCeti.iteratedDeriv_eq_zero_of_forall_exp_mul`: the Taylor coefficients of degree `j ≠ l`
  vanish.
* `DifferentiableOn.eq_pow_smul_of_forall_exp_mul`: `f z = (f^{(j)}(0) / j!) z ^ j` if `l = j`.
* `TauCeti.eq_zero_of_forall_exp_mul`: `f = 0` if `l` is not a natural number.
-/

public section

open Complex Metric
open scoped Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {r l : ℝ}

/-- If `f` is holomorphic on `B(0, r)` and `f (e^{iθ} z) = e^{ilθ} f z` there, then the Taylor
coefficients of `f` at `0` of degree `j ≠ l` vanish. -/
theorem iteratedDeriv_eq_zero_of_forall_exp_mul [CompleteSpace E] (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (h : ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) r, f (exp (θ * I) * z) = exp (l * θ * I) • f z) {j : ℕ}
    (hj : (j : ℝ) ≠ l) : iteratedDeriv j f 0 = 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hcoeff (θ : ℝ) :
      exp (θ * I) ^ j • iteratedDeriv j f 0 = exp (l * θ * I) • iteratedDeriv j f 0 := by
    have hmaps : Set.MapsTo (exp (θ * I) * ·) (ball (0 : ℂ) r) (ball 0 r) := fun z hz ↦ by
      simpa [norm_exp_ofReal_mul_I] using hz
    have h1 := iteratedDerivWithin_comp_const_smul (n := j) h0 isOpen_ball.uniqueDiffOn
      (hf.contDiffOn isOpen_ball) (exp (θ * I)) hmaps
    have h2 := iteratedDerivWithin_congr (n := j) (h θ) h0
    rwa [h2, iteratedDerivWithin_fun_const_smul_field, mul_zero,
      iteratedDerivWithin_of_isOpen isOpen_ball h0, eq_comm] at h1
  -- at `θ = π / (l - j)` the two characters differ by the factor `-1`
  have hlj : ((l : ℂ) - j) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hj.symm
  have hexp : exp (l * (Real.pi / (l - j) : ℝ) * I) =
      -exp ((Real.pi / (l - j) : ℝ) * I) ^ j := by
    rw [← exp_natCast_mul, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h3 := sub_eq_zero.2 (hcoeff (Real.pi / (l - j)))
  rw [← sub_smul, hexp, sub_neg_eq_add, ← two_mul] at h3
  exact (smul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero _ (exp_ne_zero _)))

/-- A holomorphic function on `B(0, r)` with `f (e^{iθ} z) = e^{ijθ} f z`, `j` a natural number, is
the monomial `(f^{(j)}(0) / j!) z ^ j`. -/
theorem _root_.DifferentiableOn.eq_pow_smul_of_forall_exp_mul [CompleteSpace E] {j : ℕ}
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (h : ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) r, f (exp (θ * I) * z) = exp (j * θ * I) • f z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : f z = z ^ j • (j ! : ℂ)⁻¹ • iteratedDeriv j f 0 := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hs := hasSum_taylorSeries_on_ball hf hz
  rw [hs.unique (hasSum_single j fun i hi ↦ ?_), sub_zero, smul_comm]
  rw [iteratedDeriv_eq_zero_of_forall_exp_mul (l := j) hr hf (by simpa using h)
    (Nat.cast_injective.ne hi), smul_zero, smul_zero]

/-- A holomorphic function on `B(0, r)` with `f (e^{iθ} z) = e^{ilθ} f z`, where the real number `l`
is not a natural number, is zero. -/
theorem eq_zero_of_forall_exp_mul [CompleteSpace E] (hl : ∀ j : ℕ, (j : ℝ) ≠ l)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (h : ∀ θ : ℝ, ∀ z ∈ ball (0 : ℂ) r, f (exp (θ * I) * z) = exp (l * θ * I) • f z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : f z = 0 := by
  rw [← (hasSum_taylorSeries_on_ball hf hz).tsum_eq]
  simp [iteratedDeriv_eq_zero_of_forall_exp_mul (pos_of_mem_ball hz) hf h (hl _)]

end TauCeti
