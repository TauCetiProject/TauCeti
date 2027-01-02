/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Div

/-!
# Factors of `X ^ N - 1` when `N` is not a zero divisor

Over a commutative ring `R`, differentiating `F = X ^ N - 1` gives `N = X F' - N F`. If
`F = f g Q`, then `F' = f' (g Q) + f (g Q)'`, so the constant `N` lies in the ideal `(f, g)`
whenever `f * g` divides `X ^ N - 1`.

When `N` is a unit, `f` and `g` are therefore coprime; this also follows from the separability of
`X ^ N - 1` (`Polynomial.separable_X_pow_sub_C_unit`). When `N` is only assumed not to be a zero
divisor of `R`, for instance for `N ≥ 1` over a ring that is torsion-free as a `ℤ`-module, the
factors still behave like pairwise coprime polynomials for divisibility: if each factor of a
product dividing `X ^ N - 1` divides `x`, so does the product.
Over `ℤ` the factors `X - 1` and `X + 1` of `X ^ 2 - 1` generate the ideal `(2, X - 1)`, so they
are not coprime, but a common multiple of them is still a multiple of `X ^ 2 - 1`.

## Main results

* `Polynomial.C_natCast_mem_span_pair_of_mul_dvd_X_pow_sub_one`: if `f * g` divides
  `X ^ N - 1`, then `N ∈ (f, g)`.
* `Polynomial.prod_dvd_of_prod_dvd_X_pow_sub_one`: if `N` is not a zero divisor, factors `f i`
  with `∏ f i ∣ X ^ N - 1` all dividing `x` have their product dividing `x`.
* `Polynomial.X_sq_sub_one_dvd_iff`: if `2` is not a zero divisor, `X ^ 2 - 1 ∣ p` exactly when `p`
  vanishes at `1` and `-1`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If `f * g` divides `X ^ N - 1`, then the constant `N` lies in the ideal `(f, g)`. -/
theorem C_natCast_mem_span_pair_of_mul_dvd_X_pow_sub_one {f g : R[X]} {N : ℕ}
    (h : f * g ∣ X ^ N - 1) : C (N : R) ∈ Ideal.span {f, g} := by
  -- Writing `X ^ N - 1 = f g Q`, the identity `N = X (X ^ N - 1)' - N (X ^ N - 1)` expresses `N`
  -- through `f` and `g` once `(f g Q)'` is expanded by the product rule.
  obtain ⟨Q, hQ⟩ := h
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hd := congr_arg derivative hQ
  rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, mul_assoc,
    derivative_mul] at hd
  rw [← mul_pow_sub_one hN] at hQ
  exact Ideal.mem_span_pair.2 ⟨X * derivative (g * Q) - C (N : R) * (g * Q),
    X * derivative f * Q, by linear_combination (-X) * hd + C (N : R) * hQ⟩

/-- **Factors of `X ^ N - 1` divide jointly.** If `N` is not a zero divisor of `R` and the
polynomials `f i`, `i ∈ s`, have a product dividing `X ^ N - 1`, then the product divides every
common multiple of the `f i`. The factors need not be coprime: over `ℤ`, the ideal
`(X - 1, X + 1)` is `(2, X - 1)`. -/
theorem prod_dvd_of_prod_dvd_X_pow_sub_one {ι : Type*} {s : Finset ι} {f : ι → R[X]} {N : ℕ}
    {x : R[X]} (hN : IsLeftRegular (N : R)) (hs : ∏ i ∈ s, f i ∣ X ^ N - 1)
    (hx : ∀ i ∈ s, f i ∣ x) : ∏ i ∈ s, f i ∣ x := by
  classical
  have hmonic : (X ^ N - 1 : R[X]).Monic := by
    rcases eq_or_ne N 0 with rfl | hN0
    · -- `0` is not a zero divisor only in the zero ring.
      have : Subsingleton R := isLeftRegular_zero_iff_subsingleton.1 (by simpa using hN)
      exact monic_of_subsingleton _
    · exact monic_X_pow_sub_one hN0
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi] at hs ⊢
    exact hmonic.mul_dvd_of_C_mem_span_pair (dvd_of_mul_right_dvd hs) hN
      (C_natCast_mem_span_pair_of_mul_dvd_X_pow_sub_one hs) (hx i (Finset.mem_insert_self i s))
      (ih (dvd_of_mul_left_dvd hs) fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

/-- **Multiples of `X ^ 2 - 1`.** If `2` is not a zero divisor of `R`, the multiples of `X ^ 2 - 1`
are the polynomials that vanish at `1` and `-1`. Over `ZMod 2`, where `X ^ 2 - 1 = (X + 1) ^ 2`, the
polynomial `X + 1` vanishes at `1 = -1` but is not a multiple. -/
theorem X_sq_sub_one_dvd_iff {p : R[X]} (h2 : IsLeftRegular (2 : R)) :
    X ^ 2 - 1 ∣ p ↔ p.eval 1 = 0 ∧ p.eval (-1) = 0 := by
  refine ⟨?_, fun ⟨h1, h3⟩ ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    simp
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 h1
  have hr : r.IsRoot (-1) := h2 (by
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h3
    simp only [mul_zero]
    linear_combination -h3)
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
  exact ⟨q, by simp only [C_neg, C_1]; ring⟩

end Polynomial
