/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.CosPow
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.PolynomialMean
import TauCeti.Analysis.SpecialFunctions.Trigonometric.PolynomialCos
import TauCeti.Analysis.SpecialFunctions.Zonal.Laplace

/-!
# The product formula of the zonal polynomials

For `n ≥ 3` the normalized zonal polynomial `ω = ω_{n,l}` of `SO(n)` (see `TauCeti.zonalPolynomial`)
satisfies

`ω(cos a) ω(cos b) = c'_n ∫₀^π ω(cos a cos b + sin a sin b cos ψ) sin^{n-3} ψ dψ`,

with `c'_n = Γ((n - 1)/2) / (√π Γ((n - 2)/2))`. The right side is the mean of the function
`x ↦ ω(⟪ζ, x⟫)` over the points `x` of the unit sphere of `ℝⁿ` at angle `a` from a pole `η`, where
`ζ` is a point at angle `b` from `η`. The formula says that `g ↦ ω(⟪η, g η⟫)` satisfies the
functional equation of a spherical function of `(SO(n), SO(n - 1))`.

The proof uses no measure on the sphere. For fixed `b` the right side is a polynomial in `cos a`,
because the odd powers of `cos ψ` integrate to zero. Differentiation under the integral sign and
one integration by parts in `ψ` show that this polynomial satisfies the differential equation of
`ω`; in geometric terms, the mean over a parallel commutes with the Laplace operator of the sphere.
A polynomial solution is a multiple of `ω`, and the factor is found at `a = 0`.

## Main results

* `TauCeti.zonalPolynomial_eval_cos_mul_eval_cos`: the product formula, `n ≥ 3`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.4.5 (1), p. 76 (the zonal case).
* A. Wawrzyńczyk, *Group Representations and Special Functions*, (9.5.2), p. 337.

B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), `SFVK/Spheres/Addition.lean`,
has the same statement as `zonalPolynomial_eval_cos_mul_eval_cos`, proved there through a product
integral for ultraspherical polynomials; the proof here, by the differential equation, is
independent of it.
-/

public section

open Polynomial Real

namespace TauCeti

/-- The mean of a polynomial over a parallel is a polynomial in the cosine of the polar angle. -/
private theorem exists_integral_eval_eq_eval_cos (p : ℝ[X]) (A B : ℝ) (N : ℕ) :
    ∃ P : ℝ[X], ∀ a : ℝ,
      ∫ ψ in (0 : ℝ)..π, p.eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N = P.eval (cos a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P + Q, fun a ↦ ?_⟩
    rw [eval_add, ← hP, ← hQ, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [eval_add, add_mul]
  | monomial k c =>
    refine ⟨∑ j ∈ Finset.range (k + 1),
      C (c * B ^ j * A ^ (k - j) * k.choose j * ∫ ψ in (0 : ℝ)..π, cos ψ ^ j * sin ψ ^ N) *
        (X ^ (k - j) * (1 - X ^ 2) ^ (j / 2)), fun a ↦ ?_⟩
    have hexp (ψ : ℝ) : (monomial k c).eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N =
        ∑ j ∈ Finset.range (k + 1),
          (c * (sin a * B) ^ j * (cos a * A) ^ (k - j) * k.choose j) *
            (cos ψ ^ j * sin ψ ^ N) := by
      rw [eval_monomial, add_comm, add_pow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    rcases j.even_or_odd' with ⟨i, rfl | rfl⟩
    · rw [Nat.mul_div_cancel_left _ two_pos, ← sin_sq, ← pow_mul]
      ring
    · rw [integral_cos_pow_odd_mul_sin_pow]
      ring

/-- The mean over a parallel of a solution of the zonal differential equation: the integrand of
the equation in the polar angle is a total derivative in `ψ`. -/
private theorem integral_zonalODE_eq_zero {p : ℝ[X]} {A B lam : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (N : ℕ)
    (hp : (1 - X ^ 2) * derivative (derivative p) - C ((N : ℝ) + 2) * X * derivative p +
      C lam * p = 0) (a : ℝ) :
    ∫ ψ in (0 : ℝ)..π, (sin a ^ 2 * (((derivative (derivative p)).eval
        (cos a * A + sin a * B * cos ψ) * (-sin a * A + cos a * B * cos ψ) ^ 2 -
          (derivative p).eval (cos a * A + sin a * B * cos ψ) *
            (cos a * A + sin a * B * cos ψ)) * sin ψ ^ N) +
      (N + 1) * sin a * cos a * ((derivative p).eval (cos a * A + sin a * B * cos ψ) *
        (-sin a * A + cos a * B * cos ψ) * sin ψ ^ N) +
      lam * sin a ^ 2 * (p.eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N)) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ψ ↦
    sin a * B * (sin ψ ^ (N + 1) * (derivative p).eval (cos a * A + sin a * B * cos ψ)))
    (fun ψ _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
  have hu : HasDerivAt (fun ψ ↦ cos a * A + sin a * B * cos ψ) (sin a * B * -sin ψ) ψ :=
    ((hasDerivAt_cos ψ).const_mul _).const_add _
  refine ((((hasDerivAt_sin ψ).pow (N + 1)).mul
    ((Polynomial.hasDerivAt (derivative p) _).comp ψ hu)).const_mul (sin a * B)).congr_deriv ?_
  have hode := congrArg (eval (cos a * A + sin a * B * cos ψ)) hp
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero] at hode
  simp only [Function.comp_apply, Pi.pow_apply, Nat.add_sub_cancel]
  push_cast
  set p₁ := (derivative p).eval (cos a * A + sin a * B * cos ψ)
  set p₂ := (derivative (derivative p)).eval (cos a * A + sin a * B * cos ψ)
  linear_combination (-sin ψ ^ N * sin a ^ 2) * hode -
    sin a ^ 2 * sin ψ ^ N * p₂ * ((A ^ 2 + B ^ 2 * cos ψ ^ 2) * sin_sq_add_cos_sq a +
      B ^ 2 * sin_sq_add_cos_sq ψ + hAB) -
    p₁ * (N + 1) * sin ψ ^ N * sin a * B * cos ψ * sin_sq_add_cos_sq a

/-- The integrand of the mean over a parallel is jointly `C¹`. -/
private theorem contDiff_eval_parallel (q : ℝ[X]) (A B : ℝ) :
    ContDiff ℝ 1 fun z : ℝ × ℝ ↦ q.eval (cos z.1 * A + sin z.1 * B * cos z.2) := by
  have hq : ContDiff ℝ 1 fun x ↦ q.eval x := by
    simpa only [coe_aeval_eq_eval] using q.contDiff_aeval (𝕜 := ℝ) 1
  exact hq.comp (by fun_prop)

/-- A polynomial vanishes if it vanishes at `cos a` whenever `sin a ≠ 0`. -/
private theorem eq_zero_of_forall_sin_sq_mul_eval_cos {Q : ℝ[X]}
    (h : ∀ a : ℝ, sin a ^ 2 * Q.eval (cos a) = 0) : Q = 0 := by
  refine eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_)
  intro t ht
  have hs : sin (arccos t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (arccos_pos.mpr ht.2)
    (arccos_lt_pi.mpr ht.1)).ne'
  have := (mul_eq_zero.mp (h (arccos t))).resolve_left (pow_ne_zero 2 hs)
  rwa [cos_arccos ht.1.le ht.2.le] at this

/-- The mean over a parallel of a solution of the zonal differential equation, as a polynomial in
the cosine of the polar angle, solves the same equation. -/
private theorem zonalODE_of_integral_eq {p P : ℝ[X]} {A B lam : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (N : ℕ)
    (hp : (1 - X ^ 2) * derivative (derivative p) - C ((N : ℝ) + 2) * X * derivative p +
      C lam * p = 0)
    (hP : ∀ a : ℝ, ∫ ψ in (0 : ℝ)..π, p.eval (cos a * A + sin a * B * cos ψ) * sin ψ ^ N =
      P.eval (cos a)) :
    (1 - X ^ 2) * derivative (derivative P) - C ((N : ℝ) + 2) * X * derivative P +
      C lam * P = 0 := by
  have hu (a ψ : ℝ) : HasDerivAt (fun a ↦ cos a * A + sin a * B * cos ψ)
      (-sin a * A + cos a * B * cos ψ) a :=
    ((hasDerivAt_cos a).mul_const A).add (((hasDerivAt_sin a).mul_const B).mul_const _)
  have hu' (a ψ : ℝ) : HasDerivAt (fun a ↦ -sin a * A + cos a * B * cos ψ)
      (-(cos a * A + sin a * B * cos ψ)) a :=
    (((hasDerivAt_sin a).neg.mul_const A).add
      (((hasDerivAt_cos a).mul_const B).mul_const _)).congr_deriv (by ring)
  -- The first and second derivatives of the mean in the polar angle, computed in two ways.
  have h₁ (a : ℝ) : ∫ ψ in (0 : ℝ)..π, (derivative p).eval (cos a * A + sin a * B * cos ψ) *
      (-sin a * A + cos a * B * cos ψ) * sin ψ ^ N = (derivative P).eval (cos a) * -sin a := by
    refine (hasDerivAt_intervalIntegral_of_contDiffAt (t := a) (G := fun z : ℝ × ℝ ↦
      p.eval (cos z.1 * A + sin z.1 * B * cos z.2) * sin z.2 ^ N)
      (fun _ _ ↦ ((contDiff_eval_parallel p A B).mul (by fun_prop)).contDiffAt)
      (fun ψ _ ↦ ((Polynomial.hasDerivAt p _).comp a (hu a ψ)).mul_const (sin ψ ^ N))).unique ?_
    rw [funext hP]
    exact (Polynomial.hasDerivAt P _).comp a (hasDerivAt_cos a)
  have h₂ (a : ℝ) : ∫ ψ in (0 : ℝ)..π, ((derivative (derivative p)).eval
      (cos a * A + sin a * B * cos ψ) * (-sin a * A + cos a * B * cos ψ) ^ 2 -
        (derivative p).eval (cos a * A + sin a * B * cos ψ) *
          (cos a * A + sin a * B * cos ψ)) * sin ψ ^ N =
      (derivative (derivative P)).eval (cos a) * sin a ^ 2 -
        (derivative P).eval (cos a) * cos a := by
    refine (hasDerivAt_intervalIntegral_of_contDiffAt (t := a) (G := fun z : ℝ × ℝ ↦
      (derivative p).eval (cos z.1 * A + sin z.1 * B * cos z.2) *
        (-sin z.1 * A + cos z.1 * B * cos z.2) * sin z.2 ^ N)
      (r := fun ψ ↦ ((derivative (derivative p)).eval (cos a * A + sin a * B * cos ψ) *
        (-sin a * A + cos a * B * cos ψ) ^ 2 - (derivative p).eval (cos a * A + sin a * B * cos ψ) *
          (cos a * A + sin a * B * cos ψ)) * sin ψ ^ N)
      (fun _ _ ↦ (((contDiff_eval_parallel (derivative p) A B).mul (by fun_prop)).mul
        (by fun_prop)).contDiffAt)
      (fun ψ _ ↦ (((Polynomial.hasDerivAt (derivative p) _).comp a (hu a ψ)).mul
        (hu' a ψ)).mul_const (sin ψ ^ N) |>.congr_deriv
          (by simp only [Function.comp_apply]; ring))).unique ?_
    rw [funext h₁]
    exact (((Polynomial.hasDerivAt (derivative P) _).comp a (hasDerivAt_cos a)).mul
      (hasDerivAt_sin a).neg).congr_deriv (by
        simp only [Function.comp_apply, Pi.neg_apply]
        ring)
  -- The equation holds at `cos a` for every `a`, after multiplication by `sin a ^ 2`.
  refine eq_zero_of_forall_sin_sq_mul_eval_cos fun a ↦ ?_
  have h := integral_zonalODE_eq_zero hAB N hp a
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₁, h₂, hP] at h
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, ← sin_sq]
  linear_combination h

/-- **Product formula of the zonal polynomials.** For `n ≥ 3`, `ω(cos a) ω(cos b) =
c'_n ∫₀^π ω(cos a cos b + sin a sin b cos ψ) sin^{n-3} ψ dψ`, where `ω = ω_{n,l}` and
`c'_n = Γ((n - 1)/2) / (√π Γ((n - 2)/2))`. -/
theorem zonalPolynomial_eval_cos_mul_eval_cos {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (a b : ℝ) :
    (zonalPolynomial n l).eval (cos a) * (zonalPolynomial n l).eval (cos b) =
      Gamma (((n : ℝ) - 1) / 2) / (√π * Gamma (((n : ℝ) - 2) / 2)) *
        ∫ ψ in (0 : ℝ)..π, (zonalPolynomial n l).eval (cos a * cos b + sin a * sin b * cos ψ) *
          sin ψ ^ (n - 3) := by
  have hcast : ((n - 3 : ℕ) : ℝ) + 2 = n - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  obtain ⟨P, hP⟩ :=
    exists_integral_eval_eq_eval_cos (zonalPolynomial n l) (cos b) (sin b) (n - 3)
  have hode := zonalODE_of_integral_eq (cos_sq_add_sin_sq b) (n - 3)
    (by rw [hcast]; exact zonalPolynomial_ode (by omega) l) hP
  rw [hcast] at hode
  have hP1 := hP 0
  simp only [cos_zero, sin_zero, one_mul, zero_mul, add_zero,
    intervalIntegral.integral_const_mul] at hP1
  rw [hP, eq_C_mul_zonalPolynomial_of_ode (by omega) hode, eval_mul, eval_C, ← hP1]
  linear_combination (-(zonalPolynomial n l).eval (cos a) * (zonalPolynomial n l).eval (cos b)) *
    mul_integral_sin_pow_eq_one hn

end TauCeti
