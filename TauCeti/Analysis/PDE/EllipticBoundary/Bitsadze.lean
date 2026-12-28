/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Separation.Basic
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Bitsadze's Dirichlet problem on the disc

Bitsadze's operator `∂_{\bar z}²` on `ℂ = ℝ²` is elliptic, but not properly elliptic: the double
root of its restricted symbol lies in the upper or the lower half-plane according to the
orientation of the frequencies (`TauCeti.upperRootCount_aeval_bitsadzeSymbol`). This file shows
the consequence for the Dirichlet problem on the unit disc `D`: its kernel is infinite-dimensional.

The kernel contains `(1 - |z|²) f(z)` for every holomorphic `f`. Indeed `1 - |z|² = 1 - z \bar z`
vanishes on the unit circle, and the Leibniz rule gives
`∂_{\bar z}((1 - z \bar z) f) = -z f` (`TauCeti.conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one`),
which is again holomorphic, so a second `∂_{\bar z}` kills it
(`TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one`). Taking
`f(z) = zⁿ` gives the functions `(1 - |z|²) zⁿ`, `n ≥ 0`, which are polynomials in `z` and `\bar z`
and so smooth on the closed disc. They are linearly independent on the closed disc
(`TauCeti.bitsadze_kernel_linearIndependent`): a vanishing finite combination
`(1 - |z|²) p(z)` forces the polynomial `p` to vanish on the open disc, hence to be zero.

The derivative `∂_{\bar z}` is `TauCeti.conjWirtingerDeriv`, evaluated at the direction `1`.

## Main results

* `TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one`:
  `∂_{\bar z}²((1 - |z|²) f) = 0` wherever `f` is holomorphic.
* `TauCeti.bitsadze_kernel`: `(1 - |z|²) zⁿ` solves `∂_{\bar z}² u = 0` on `ℂ` and vanishes on the
  unit circle.
* `TauCeti.bitsadze_kernel_linearIndependent`: these functions are linearly independent on the
  closed unit disc.

## References

* A. V. Bitsadze, *On the uniqueness of solutions of the Dirichlet problem for elliptic partial
  differential equations*, Uspekhi Mat. Nauk 3 (1948), 211–212.
* J. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapter 9.
-/

public section

namespace TauCeti

open Complex Metric Filter Polynomial
open scoped ComplexConjugate Topology

/-- The conjugate Wirtinger derivative of `(1 - |z|²) f(z)` for `f` holomorphic at `z`:
`∂_{\bar z}((1 - z \bar z) f)(z) = -z f(z)`. -/
theorem conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    conjWirtingerDeriv (fun w ↦ (1 - w * conj w) * f w) z 1 = -z * f z := by
  -- Split off the holomorphic part `f`, and write the rest as `h (conj u + v)` with `h = -z f`,
  -- `u = id` and `v = 0`, the form of `TauCeti.conjWirtingerDeriv_mul_conj_add`.
  have hsplit : (fun w ↦ (1 - w * conj w) * f w) =
      fun w ↦ f w + -(w * f w) * (conj w + 0) := by
    funext w
    ring
  have hg : DifferentiableAt ℂ (fun w ↦ -(w * f w)) z := (differentiableAt_id.mul hf).neg
  have hconj : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := conjCLE.differentiableAt
  have hmul := conjWirtingerDeriv_mul_conj_add (u := fun w ↦ w) (v := fun _ ↦ 0) hg
    differentiableAt_id (differentiableAt_const 0)
  beta_reduce at hmul
  have hc : DifferentiableAt ℝ (fun w ↦ -(w * f w) * (conj w + 0)) z :=
    (hg.restrictScalars ℝ).mul (hconj.add_const 0)
  rw [hsplit, conjWirtingerDeriv_fun_add (hf.restrictScalars ℝ) hc,
    hf.conjWirtingerDeriv_eq_zero, zero_add, hmul]
  simp

/-- `∂_{\bar z}²((1 - |z|²) f) = 0` at every point near which `f` is holomorphic: the first
derivative is the holomorphic function `-z f(z)`. -/
theorem conjWirtingerDeriv_conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    conjWirtingerDeriv
      (fun w ↦ conjWirtingerDeriv (fun ζ ↦ (1 - ζ * conj ζ) * f ζ) w 1) z 1 = 0 := by
  have heq : (fun w ↦ conjWirtingerDeriv (fun ζ ↦ (1 - ζ * conj ζ) * f ζ) w 1) =ᶠ[𝓝 z]
      fun w ↦ -w * f w :=
    hf.mono fun w hw ↦ conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one hw
  have hd : DifferentiableAt ℂ (fun w ↦ -w * f w) z :=
    differentiableAt_id.neg.mul hf.self_of_nhds
  rw [heq.conjWirtingerDeriv_eq, hd.conjWirtingerDeriv_eq_zero]
  simp

/-- **Bitsadze's kernel.** The functions `(1 - |z|²) zⁿ` solve `∂_{\bar z}² u = 0` on `ℂ` and
vanish on the unit circle, so they lie in the kernel of the Dirichlet problem for Bitsadze's
operator `∂_{\bar z}²` on the unit disc. -/
theorem bitsadze_kernel (n : ℕ) :
    (∀ z : ℂ, conjWirtingerDeriv
        (fun w ↦ conjWirtingerDeriv (fun ζ : ℂ ↦ (1 - ζ * conj ζ) * ζ ^ n) w 1) z 1 = 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (1 - z * conj z) * z ^ n = 0 :=
  ⟨fun _ ↦ conjWirtingerDeriv_conjWirtingerDeriv_one_sub_mul_conj_mul_apply_one
      (Eventually.of_forall fun _ ↦ differentiableAt_pow n),
    fun z hz ↦ by
      rw [one_sub_mul_conj_eq_ofReal, mem_sphere_zero_iff_norm.1 hz]
      simp⟩

/-- **Bitsadze's kernel is infinite-dimensional.** The functions `(1 - |z|²) zⁿ`, `n ≥ 0`, of
`TauCeti.bitsadze_kernel` are linearly independent as functions on the closed unit disc, so the
kernel of the Dirichlet problem for `∂_{\bar z}²` on the disc contains infinitely many linearly
independent functions. -/
theorem bitsadze_kernel_linearIndependent :
    LinearIndependent ℂ fun (n : ℕ) (ζ : closedBall (0 : ℂ) 1) ↦
      (1 - (ζ : ℂ) * conj (ζ : ℂ)) * (ζ : ℂ) ^ n := by
  -- The family is the image of the monomial basis of `ℂ[X]` under the linear map
  -- `p ↦ (ζ ↦ (1 - |ζ|²) p(ζ))`, which is injective.
  let Φ : ℂ[X] →ₗ[ℂ] closedBall (0 : ℂ) 1 → ℂ :=
    LinearMap.pi fun ζ ↦ (1 - (ζ : ℂ) * conj (ζ : ℂ)) • leval (ζ : ℂ)
  have hΦ : ∀ p ζ, Φ p ζ = (1 - (ζ : ℂ) * conj (ζ : ℂ)) * p.eval (ζ : ℂ) := by
    simp [Φ]
  have hker : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp ↦ p.eq_zero_of_infinite_isRoot ?_
    refine (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).mono fun z hz ↦ ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h := congrFun hp ⟨z, hz'⟩
    rw [hΦ, Pi.zero_apply] at h
    refine (mul_eq_zero.1 h).resolve_left fun h0 ↦ ?_
    rw [one_sub_mul_conj_eq_ofReal, ofReal_eq_zero] at h0
    exact (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).ne' h0
  convert (basisMonomials ℂ).linearIndependent.map' Φ hker using 1
  funext n ζ
  simp [hΦ, coe_basisMonomials]

end TauCeti
