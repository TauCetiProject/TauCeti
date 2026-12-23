/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.CyclicInvariants.SemiInvariant

/-!
# The zonal polynomials of `SO(n)`

The normalized zonal polynomial `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` is, for
`n ≥ 3`, the zonal spherical function of the pair `(SO(n), SO(n - 1))`, as a function of
`t = ⟪η, g η⟫` (Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
§9.3.2 (2)–(4), p. 47; Wawrzyńczyk, *Group Representations and Special Functions*, (9.2.11),
p. 330). For `n = 2` the spherical functions of `(SO(2), SO(1))` are the characters
`exp (i l θ)` and `exp (-i l θ)` of the abelian group `SO(2)`, and `ω_{2,l}(cos θ) = cos (l θ)` is
their average rather than a spherical function.

The zonal polynomial is defined here by its terminating hypergeometric sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`, so that it is a real polynomial
for every `n`. For `n ≤ 1` the lower parameter `(n - 1)/2` is not positive, a denominator may
vanish, and the value is junk.

For `n ≥ 2` the zonal polynomial has degree `l` and the parity of `l`. In dimensions `2`, `3`
and `4` it is the Chebyshev polynomial `T_l`, the Legendre polynomial `P_l = P_l^{(0,0)}` and
`U_l/(l + 1)`, with `U_l` the Chebyshev polynomial of the second kind.

## Main definitions and results

* `TauCeti.zonalPolynomial n l`: the zonal polynomial `ω_{n,l}`.
* `TauCeti.zonalPolynomial_eval_one`: `ω_{n,l}(1) = 1`, for every `n`.
* `TauCeti.zonalPolynomial_eq_comp`: `ω_{n,l}` is the terminating Gauss series
  `TauCeti.ordinaryHypergeometricPolynomial l (l + n - 2) ((n - 1)/2)` composed with
  `s = (1 - t)/2`.
* `TauCeti.zonalPolynomial_eval_eq_ordinaryHypergeometric`:
  `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)`, over `ℝ` or `ℂ`.
* `TauCeti.zonalPolynomial_comp_neg`: the parity `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`.
* `TauCeti.zonalPolynomial_eval_neg_one`: `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`.
* `TauCeti.natDegree_zonalPolynomial`: `ω_{n,l}` has degree `l` for `n ≥ 2`.
* `TauCeti.coeff_zonalPolynomial_eq_zero_of_not_even`: for `n ≥ 2` only the coefficients of the
  parity of `l` are nonzero.
* `TauCeti.derivative_zonalPolynomial`: `ω_{n,l+1}' = ((l + 1)(l + n - 1)/(n - 1)) ω_{n+2,l}`.
* `TauCeti.zonalPolynomial_ode`: the differential equation
  `(1 - t²) ω'' - (n - 1) t ω' + l(l + n - 2) ω = 0` for `n ≠ 1`.
* `TauCeti.eq_C_mul_zonalPolynomial_of_ode`: for `n ≠ 1`, every polynomial solution `P` of that
  differential equation is `P(1) ω_{n,l}`.
* `TauCeti.zonalPolynomial_eq_C_mul_jacobi`: `ω_{n,l} = (l! / ((n-1)/2)_l) P_l^{(α,α)}` with
  `α = (n - 3)/2`, for `n ≠ 1`.
* `TauCeti.zonalPolynomial_two`, `TauCeti.zonalPolynomial_three`,
  `TauCeti.zonalPolynomial_four`: `ω_{2,l} = T_l`, `ω_{3,l} = P_l^{(0,0)}` and
  `(l + 1) ω_{4,l} = U_l`.

## Implementation notes

In the variable `s = (1 - t)/2` the zonal polynomial is the terminating Gauss series, which solves
Gauss's hypergeometric equation with `a + b + 1 = 2c`. This equation is invariant under
`s ↦ 1 - s`, which is `t ↦ -t`, so the reflection of the series multiplies it by `(-1)ˡ`
(`TauCeti.ordinaryHypergeometricPolynomial_comp_one_sub_X`). The three special cases
compare the hypergeometric form with the terminating series of the Chebyshev and Legendre
polynomials (`TauCeti.chebyshevT_eq_ordinaryHypergeometric`,
`TauCeti.chebyshevU_eq_ordinaryHypergeometric`,
`TauCeti.shiftedLegendre_eval_eq_ordinaryHypergeometric`).

The same equation, read back in the variable `t`, is the differential equation of the zonal
polynomial, and the derivative of the terminating series
(`TauCeti.derivative_ordinaryHypergeometricPolynomial`) gives its derivative.

The definition, `TauCeti.zonalPolynomial_def`, `TauCeti.zonalPolynomial_zero_right`,
`TauCeti.zonalPolynomial_eval_one` and `TauCeti.zonalPolynomial_one_right` are adapted from
lean-SFVK (<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/Basic/Zonal.lean`
(`SFVK.Spheres.zonalPolynomial` and its lemmas), and
`TauCeti.coeff_zonalPolynomial_eq_zero_of_not_even` from its file `SFVK/Spheres/Zonal.lean`; its
proofs of the other results go through lean-DLMF's Gegenbauer polynomials and Gauss functions and
are not used here.
-/

public section

open Polynomial

open scoped Nat

namespace TauCeti

/-- The normalized zonal polynomial `ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` of
`SO(n)`, as the terminating sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`. For `n ≥ 3` it is
`C_l^{(n-2)/2}(t) / C_l^{(n-2)/2}(1)`; for `n = 2` it is the Chebyshev polynomial `T_l`, and for
`n = 3` the Legendre polynomial `P_l`. For `n ≤ 1` the lower parameter is not positive and the
value is junk. -/
noncomputable def zonalPolynomial (n l : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (l + 1),
    C ((ascPochhammer ℝ k).eval (-(l : ℝ)) * (ascPochhammer ℝ k).eval ((l : ℝ) + n - 2) /
      ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * k !)) * (C (1 / 2) * (1 - X)) ^ k

/-- The zonal polynomial is the terminating sum
`∑_{k ≤ l} (-l)ₖ (l + n - 2)ₖ / (((n - 1)/2)ₖ k!) ((1 - t)/2)ᵏ`. -/
theorem zonalPolynomial_def (n l : ℕ) :
    zonalPolynomial n l = ∑ k ∈ Finset.range (l + 1),
      C ((ascPochhammer ℝ k).eval (-(l : ℝ)) * (ascPochhammer ℝ k).eval ((l : ℝ) + n - 2) /
        ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * k !)) * (C (1 / 2) * (1 - X)) ^ k := by
  rw [zonalPolynomial]

/-- `ω_{n,0} = 1`, for every `n`. -/
@[simp]
theorem zonalPolynomial_zero_right (n : ℕ) : zonalPolynomial n 0 = 1 := by
  simp [zonalPolynomial_def]

/-- In dimension one the lower parameter is zero, so only the constant term survives. -/
@[simp]
theorem zonalPolynomial_one_left (l : ℕ) : zonalPolynomial 1 l = 1 := by
  simp [zonalPolynomial_def, Finset.sum_range_succ', ascPochhammer_eval_zero]

/-- `ω_{n,l}(1) = 1`, for every `n`. -/
@[simp]
theorem zonalPolynomial_eval_one (n l : ℕ) : (zonalPolynomial n l).eval 1 = 1 := by
  rw [zonalPolynomial_def, eval_finsetSum, Finset.sum_range_succ']
  simp

/-- `ω_{n,1} = X` for `n ≥ 2`. -/
theorem zonalPolynomial_one_right {n : ℕ} (hn : 2 ≤ n) : zonalPolynomial n 1 = X := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [zonalPolynomial_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, map_one]
  have h2 : (-(1 : ℝ)) * (1 + n - 2) / ((n - 1) / 2) = -2 := by
    field_simp
    ring
  rw [h2, ← mul_assoc, ← C_mul]
  norm_num

/-! ### The zonal polynomial as a terminating Gauss series -/

/-- The zonal polynomial is the terminating Gauss series `₂F₁(-l, l + n - 2; (n - 1)/2; s)`
(`TauCeti.ordinaryHypergeometricPolynomial`) composed with `s = (1 - t)/2`. -/
theorem zonalPolynomial_eq_comp (n l : ℕ) :
    zonalPolynomial n l = (ordinaryHypergeometricPolynomial l ((l : ℝ) + n - 2)
      (((n : ℝ) - 1) / 2)).comp (C (1 / 2) * (1 - X)) := by
  simp only [zonalPolynomial_def, ordinaryHypergeometricPolynomial_def, sum_comp, mul_comp,
    C_comp, X_pow_comp, ordinaryHypergeometricCoefficient_eq_div]

/-- For `n ≥ 2` the lower parameter `(n - 1)/2` is positive, so it is not a nonpositive
integer. -/
private theorem natCast_ne_neg_lowerParameter {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) ≠ -(((n : ℝ) - 1) / 2) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  intro h
  linarith

/-- For `n ≥ 2` the upper parameter `l + n - 2` is not one of `0, -1, …, -(l - 1)`. -/
private theorem natCast_ne_neg_upperParameter {n l : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j < l) :
    (j : ℝ) ≠ -((l : ℝ) + n - 2) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (j : ℝ) + 1 ≤ l := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  intro h
  linarith

/-- For `n ≠ 1` the lower parameter `(n - 1)/2` is not a nonpositive integer: it is `-1/2` for
`n = 0` and positive for `n ≥ 2`. -/
private theorem natCast_ne_neg_lowerParameter_of_ne_one {n : ℕ} (hn : n ≠ 1) (k : ℕ) :
    (k : ℝ) ≠ -(((n : ℝ) - 1) / 2) := by
  intro h
  rcases Nat.lt_or_gt_of_ne hn with hn | hn
  · obtain rfl : n = 0 := by omega
    have hreal : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 2 * k = 1 := by exact_mod_cast hreal
    omega
  · exact natCast_ne_neg_lowerParameter hn k h

/-! ### Parity and degree -/

/-- **Parity.** `ω_{n,l}(-t) = (-1)ˡ ω_{n,l}(t)` for `n ≥ 2`. -/
theorem zonalPolynomial_comp_neg {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).comp (-X) = (-1) ^ l * zonalPolynomial n l := by
  -- `t ↦ -t` is `s ↦ 1 - s` in the variable `s = (1 - t)/2`
  have hs : (C (1 / 2) * (1 - X) : ℝ[X]).comp (-X) =
      (1 - X : ℝ[X]).comp (C (1 / 2) * (1 - X)) := by
    have h : (C (1 / 2) : ℝ[X]) * 2 = 1 := by
      rw [← C_ofNat, ← C_mul]
      norm_num
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    linear_combination h
  have hpar : (-l : ℝ) + ((l : ℝ) + n - 2) + 1 = 2 * (((n : ℝ) - 1) / 2) := by ring
  rw [zonalPolynomial_eq_comp, comp_assoc, hs, ← comp_assoc,
    ordinaryHypergeometricPolynomial_comp_one_sub_X hpar (natCast_ne_neg_upperParameter hn)
      (natCast_ne_neg_lowerParameter hn), mul_comp, ← zonalPolynomial_eq_comp]
  simp

/-- `ω_{n,l}(-1) = (-1)ˡ` for `n ≥ 2`. -/
theorem zonalPolynomial_eval_neg_one {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).eval (-1) = (-1) ^ l := by
  simpa using congrArg (eval 1) (zonalPolynomial_comp_neg hn l)

/-- **Degree.** `ω_{n,l}` has degree `l` for `n ≥ 2`. -/
theorem natDegree_zonalPolynomial {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (zonalPolynomial n l).natDegree = l := by
  rw [zonalPolynomial_eq_comp, natDegree_comp,
    natDegree_ordinaryHypergeometricPolynomial (natCast_ne_neg_upperParameter hn)
      fun j _ ↦ natCast_ne_neg_lowerParameter hn j,
    natDegree_C_mul (by norm_num), natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X,
    mul_one]

/-- The zonal polynomial has no coefficients of parity opposite to its degree: for `n ≥ 2`, the
coefficient of `tʲ` in `ω_{n,l}` vanishes when `l - j` is odd. -/
theorem coeff_zonalPolynomial_eq_zero_of_not_even {n l j : ℕ} (hn : 2 ≤ n)
    (hpar : ¬Even (l - j)) : (zonalPolynomial n l).coeff j = 0 := by
  have hp : (zonalPolynomial n l).comp (C (-1) * X) =
      C ((-1 : ℝ) ^ l) * zonalPolynomial n l := by
    simpa using zonalPolynomial_comp_neg hn l
  apply ((zonalPolynomial n l).comp_C_mul_X_eq_C_pow_mul_iff (by decide : 0 < 2)
    (IsPrimitiveRoot.neg_one 0 (by decide))).mp hp j
  intro hmod
  apply hpar
  rw [Nat.even_iff]
  omega

/-! ### Derivative and differential equation -/

/-- **Derivative.** `ω_{n,l+1}' = ((l + 1)(l + n - 1)/(n - 1)) ω_{n+2,l}`. For `n = 1` both
sides vanish, by the convention `x / 0 = 0`. At `n = 0` this is a nonsingular algebraic
extension without the spherical interpretation. -/
theorem derivative_zonalPolynomial (n l : ℕ) :
    derivative (zonalPolynomial n (l + 1)) =
      C (((l : ℝ) + 1) * ((l : ℝ) + n - 1) / ((n : ℝ) - 1)) * zonalPolynomial (n + 2) l := by
  rw [zonalPolynomial_eq_comp, zonalPolynomial_eq_comp, derivative_comp,
    derivative_ordinaryHypergeometricPolynomial]
  have hb : ((l + 1 : ℕ) : ℝ) + n - 2 + 1 = (l : ℝ) + (n + 2 : ℕ) - 2 := by push_cast; ring
  have hc : ((n : ℝ) - 1) / 2 + 1 = ((n + 2 : ℕ) - 1) / 2 := by push_cast; ring
  rw [hb, hc]
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_one, derivative_X, zero_mul,
    zero_add, zero_sub, mul_comp, C_comp]
  -- the factor `-1/2` is the derivative of `s = (1 - t)/2`
  have hC : C (((l : ℝ) + 1) * ((l : ℝ) + n - 1) / ((n : ℝ) - 1)) =
      -(C (-((l : ℝ) + 1) * (((l + 1 : ℕ) : ℝ) + n - 2) / (((n : ℝ) - 1) / 2)) * C (1 / 2)) := by
    rw [← C_mul, ← C_neg]
    congr 1
    push_cast
    rcases eq_or_ne ((n : ℝ) - 1) 0 with h | h
    · simp [h]
    · field_simp
      ring
  rw [hC]
  ring

/-- **Change of variables.** The substitution `s = (1 - t)/2` turns Gauss's equation with the
parameters `(-l, l + n - 2; (n - 1)/2)` of `ω_{n,l}` into the differential equation
`(1 - t²) P'' - (n - 1) t P' + l(l + n - 2) P = 0`: for `P(t) = R((1 - t)/2)` the operator of the
latter applied to `P` is the Gauss operator applied to `R`, composed with the substitution. -/
private theorem zonalODE_comp_eq (n l : ℕ) (R : ℝ[X]) :
    (1 - X ^ 2) * derivative (derivative (R.comp (C (1 / 2) * (1 - X)))) -
        C ((n : ℝ) - 1) * X * derivative (R.comp (C (1 / 2) * (1 - X))) +
      C ((l : ℝ) * ((l : ℝ) + n - 2)) * R.comp (C (1 / 2) * (1 - X)) =
    (X * (1 - X) * derivative (derivative R) +
        (C (((n : ℝ) - 1) / 2) - C (-(l : ℝ) + ((l : ℝ) + n - 2) + 1) * X) * derivative R -
      C (-(l : ℝ) * ((l : ℝ) + n - 2)) * R).comp (C (1 / 2) * (1 - X)) := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_sub, derivative_one,
    derivative_X, derivative_neg, zero_mul, zero_add, zero_sub, neg_zero, mul_zero, eval_mul,
    eval_sub, eval_add, eval_comp, eval_C, eval_X, eval_one, eval_pow, eval_neg]
  ring

/-- **Differential equation.** For `n ≠ 1`,
`(1 - t²) ω'' - (n - 1) t ω' + l(l + n - 2) ω = 0`: Gauss's hypergeometric equation in the
variable `s = (1 - t)/2`. For `n = 1` the lower parameter `(n - 1)/2` vanishes and the equation
can fail: for `l = 2`, `ω_{1,2} = 1` and the left side is `2`. -/
theorem zonalPolynomial_ode {n : ℕ} (hn : n ≠ 1) (l : ℕ) :
    (1 - X ^ 2) * derivative (derivative (zonalPolynomial n l)) -
        C ((n : ℝ) - 1) * X * derivative (zonalPolynomial n l) +
      C ((l : ℝ) * ((l : ℝ) + n - 2)) * zonalPolynomial n l = 0 := by
  rw [zonalPolynomial_eq_comp, zonalODE_comp_eq, gaussEquation_ordinaryHypergeometricPolynomial l
    (natCast_ne_neg_lowerParameter_of_ne_one hn), zero_comp]

/-- **Uniqueness for the differential equation.** For `n ≠ 1`, every polynomial solution `P` of
`(1 - t²) P'' - (n - 1) t P' + l(l + n - 2) P = 0` is `P(1) ω_{n,l}`: in the variable
`s = (1 - t)/2` the equation is Gauss's equation, whose polynomial solutions are determined by their
constant term. -/
theorem eq_C_mul_zonalPolynomial_of_ode {n : ℕ} (hn : n ≠ 1) {l : ℕ} {P : ℝ[X]}
    (hP : (1 - X ^ 2) * derivative (derivative P) - C ((n : ℝ) - 1) * X * derivative P +
      C ((l : ℝ) * ((l : ℝ) + n - 2)) * P = 0) :
    P = C (P.eval 1) * zonalPolynomial n l := by
  set R := P.comp (1 - C 2 * X) with hRdef
  -- `t ↦ 1 - 2t` and `t ↦ (1 - t)/2` are inverse
  have hPR : P = R.comp (C (1 / 2) * (1 - X)) := by
    have h : (1 - C 2 * X : ℝ[X]).comp (C (1 / 2) * (1 - X)) = X := by
      have h2 : (C 2 : ℝ[X]) * C (1 / 2) = 1 := by
        rw [← C_mul]
        norm_num
      simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
      linear_combination (X - 1) * h2
    rw [hRdef, comp_assoc, h, comp_X]
  -- so `R(s) = P(1 - 2s)` solves Gauss's equation with the parameters of `ω_{n,l}`
  have hR : X * (1 - X) * derivative (derivative R) +
      (C (((n : ℝ) - 1) / 2) - C (-(l : ℝ) + ((l : ℝ) + n - 2) + 1) * X) * derivative R -
        C (-(l : ℝ) * ((l : ℝ) + n - 2)) * R = 0 := by
    rw [hPR, zonalODE_comp_eq] at hP
    refine Polynomial.funext fun s ↦ ?_
    have hs : eval (1 - 2 * s) (C (1 / 2) * (1 - X) : ℝ[X]) = s := by
      simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]
      ring
    simpa only [eval_comp, hs, eval_zero] using congrArg (eval (1 - 2 * s)) hP
  have hRF : R = C (R.coeff 0) *
      ordinaryHypergeometricPolynomial l ((l : ℝ) + n - 2) (((n : ℝ) - 1) / 2) := by
    ext k
    rw [coeff_C_mul, coeff_ordinaryHypergeometricPolynomial,
      coeff_eq_coeff_zero_mul_of_gaussEquation (natCast_ne_neg_lowerParameter_of_ne_one hn) hR k]
  have hR0 : R.coeff 0 = P.eval 1 := by
    rw [coeff_zero_eq_eval_zero, hRdef, eval_comp]
    simp
  conv_lhs => rw [hPR, hRF, mul_comp, C_comp, ← zonalPolynomial_eq_comp, hR0]

/-! ### The hypergeometric form and the special dimensions -/

/-- **Hypergeometric form.** Over `ℝ` or `ℂ`,
`ω_{n,l}(t) = ₂F₁(-l, l + n - 2; (n - 1)/2; (1 - t)/2)` for every `t` and every `n`. -/
theorem zonalPolynomial_eval_eq_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (n l : ℕ) (t : 𝕂) :
    ((zonalPolynomial n l).map (algebraMap ℝ 𝕂)).eval t =
      ₂F₁ (-l : 𝕂) ((l : 𝕂) + n - 2) (((n : 𝕂) - 1) / 2) ((1 - t) / 2) := by
  rw [zonalPolynomial_eq_comp, map_comp, eval_comp, map_ordinaryHypergeometricPolynomial,
    ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, map_X, eval_mul,
    eval_C, eval_sub, eval_one, eval_X, map_add, map_sub, map_natCast, map_div₀, map_ofNat,
    map_one]
  congr 1
  ring

/-- **`n = 2`: Chebyshev.** `ω_{2,l} = T_l`. -/
theorem zonalPolynomial_two (l : ℕ) : zonalPolynomial 2 l = Chebyshev.T ℝ l := by
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [zonalPolynomial_eval_eq_ordinaryHypergeometric, Chebyshev.map_T,
    chebyshevT_eq_ordinaryHypergeometric]
  congr 2 <;> push_cast <;> ring

/-- **`n = 3`: Legendre.** `ω_{3,l} = P_l = P_l^{(0,0)}`. -/
theorem zonalPolynomial_three (l : ℕ) : zonalPolynomial 3 l = jacobi (0 : ℝ) 0 l := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp]
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [zonalPolynomial_eval_eq_ordinaryHypergeometric, map_comp, map_map, eval_comp,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
    shiftedLegendre_eval_eq_ordinaryHypergeometric]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, map_X, eval_mul,
    eval_C, eval_sub, eval_one, eval_X, map_div₀, map_one, map_ofNat]
  congr 1 <;> push_cast <;> ring

/-- **`n = 4`: Chebyshev of the second kind.** `(l + 1) ω_{4,l} = U_l`. -/
theorem zonalPolynomial_four (l : ℕ) :
    C ((l : ℝ) + 1) * zonalPolynomial 4 l = Chebyshev.U ℝ l := by
  refine map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (Polynomial.funext fun t ↦ ?_)
  rw [Polynomial.map_mul, eval_mul, zonalPolynomial_eval_eq_ordinaryHypergeometric, Chebyshev.map_U,
    chebyshevU_eq_ordinaryHypergeometric, Polynomial.map_C, eval_C]
  congr 1
  · simp
  · congr 2 <;> push_cast <;> ring

/-- The zonal polynomial is a multiple of a Jacobi polynomial with equal parameters: for `n ≠ 1`,
`ω_{n,l} = (l! / ((n - 1)/2)_l) P_l^{(α,α)}` with `α = (n - 3)/2`. At `n = 0`, where the zonal
polynomial has no spherical interpretation, this is an algebraic identity. -/
theorem zonalPolynomial_eq_C_mul_jacobi {n : ℕ} (hn : n ≠ 1) (l : ℕ) :
    zonalPolynomial n l = C (l ! / (ascPochhammer ℝ l).eval (((n : ℝ) - 1) / 2)) *
      jacobi (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) l := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    have h₅ : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
    have h₃ : (ascPochhammer ℝ (l + 1)).eval (((n : ℝ) - 1) / 2) =
        ((n : ℝ) - 1) / 2 * (ascPochhammer ℝ l).eval (((n : ℝ) - 1) / 2 + 1) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ]
    have h₄ : (ascPochhammer ℝ l).eval (((n : ℝ) - 1) / 2 + 1) ≠ 0 :=
      (ascPochhammer_pos l _ (by linarith [n.cast_nonneg (α := ℝ)])).ne'
    refine eq_of_derivative_eq_of_eval_eq 1 ?_ ?_
    · have h₁ : (((n + 2 : ℕ) : ℝ) - 3) / 2 = ((n : ℝ) - 3) / 2 + 1 := by push_cast; ring
      have h₂ : (((n + 2 : ℕ) : ℝ) - 1) / 2 = ((n : ℝ) - 1) / 2 + 1 := by push_cast; ring
      rw [derivative_zonalPolynomial, derivative_C_mul, derivative_jacobi, ih (by omega), h₁, h₂,
        h₃]
      simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      congr 2
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · have h₁ : ((n : ℝ) - 3) / 2 + 1 = ((n : ℝ) - 1) / 2 := by ring
      have h₂ : (ascPochhammer ℝ (l + 1)).eval (((n : ℝ) - 1) / 2) ≠ 0 :=
        h₃ ▸ mul_ne_zero (div_ne_zero h₅ two_ne_zero) h₄
      have h₆ : ((l + 1)! : ℝ) ≠ 0 := by positivity
      rw [zonalPolynomial_eval_one, eval_mul, eval_C, eval_one_jacobi, h₁, Rat.smul_def,
        ← eval_eq_smeval]
      push_cast
      field_simp

end TauCeti
