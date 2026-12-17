/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Kraus's local coefficient filters

To compare a weight-two newform with the odd Eisenstein series modulo an ideal, one
first adjusts their coefficients at the primes dividing twice the level. The two
polynomials in `krausLocalFilters` act on the respective forms by substituting the
dilation operator taking `h(z)` to `h(pz)` for `X`. In particular the quadratic term
acts by dilation by the square of the prime.

At two the newform filter removes the Euler factor. At odd primes dividing the
level the Eisenstein filter changes instead. When the prime divides the level
exactly once, `krausLocalFilters_snd_mul_eq_iff` identifies the precise obstruction
to matching the local series, after clearing their denominators. It applies directly
in a quotient ring, including modulo four.

Reference: A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*,
Canadian Journal of Mathematics 49 (1997), Appendix II, §8.1, p. 1160.
-/

public section

open Polynomial

namespace TauCeti

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- The newform and Eisenstein filters, in that order, for a prime `p` of exponent
`e` in the level and newform coefficient `a` at `p`. The table makes sense for all
natural bases, with every base other than two using the odd-prime rows. -/
noncomputable def krausLocalFilters (p e : ℕ) (a : R) : R[X] × R[X] :=
  if p = 2 then
    (if e = 0 then 1 - C a * X + 2 * X ^ 2 else if e = 1 then 1 - C a * X else 1, 1)
  else
    (1, if e = 0 then 1 else if e = 1 then 1 - C (p + 1 - a) * X
      else 1 - C (p + 1 : R) * X + C (p : R) * X ^ 2)

@[simp]
theorem krausLocalFilters_two_zero (a : R) :
    krausLocalFilters 2 0 a = (1 - C a * X + 2 * X ^ 2, 1) := by
  simp [krausLocalFilters]

@[simp]
theorem krausLocalFilters_two_one (a : R) :
    krausLocalFilters 2 1 a = (1 - C a * X, 1) := by
  simp [krausLocalFilters]

@[simp]
theorem krausLocalFilters_two_of_two_le {e : ℕ} (he : 2 ≤ e) (a : R) :
    krausLocalFilters 2 e a = (1, 1) := by
  unfold krausLocalFilters
  split_ifs <;> first | rfl | omega

@[simp]
theorem krausLocalFilters_zero_of_ne_two {p : ℕ} (hp : p ≠ 2) (a : R) :
    krausLocalFilters p 0 a = (1, 1) := by
  simp [krausLocalFilters, hp]

@[simp]
theorem krausLocalFilters_one_of_ne_two {p : ℕ} (hp : p ≠ 2) (a : R) :
    krausLocalFilters p 1 a = (1, 1 - C (p + 1 - a) * X) := by
  simp [krausLocalFilters, hp]

@[simp]
theorem krausLocalFilters_of_ne_two_of_two_le {p e : ℕ} (hp : p ≠ 2) (he : 2 ≤ e) (a : R) :
    krausLocalFilters p e a = (1, 1 - C (p + 1 : R) * X + C (p : R) * X ^ 2) := by
  unfold krausLocalFilters
  split_ifs <;> first | rfl | omega

@[simp]
theorem coeff_krausLocalFilters_fst_zero (p e : ℕ) (a : R) :
    (krausLocalFilters p e a).1.coeff 0 = 1 := by
  unfold krausLocalFilters
  split_ifs <;> simp

@[simp]
theorem coeff_krausLocalFilters_snd_zero (p e : ℕ) (a : R) :
    (krausLocalFilters p e a).2.coeff 0 = 1 := by
  unfold krausLocalFilters
  split_ifs <;> simp

/-- Both filters commute with change of coefficients, in particular reduction modulo an ideal. -/
@[simp]
theorem map_krausLocalFilters (f : R →+* S) (p e : ℕ) (a : R) :
    Prod.map (Polynomial.map f) (Polynomial.map f) (krausLocalFilters p e a) =
      krausLocalFilters p e (f a) := by
  unfold krausLocalFilters
  split_ifs <;> simp

end Ring

/-- At a prime other than two dividing the level exactly once, the filtered Eisenstein
series has the newform Euler factor precisely when `(p + 1) * (a - 1) = 0`, provided
the local eigenvalue squares to one. The identity is written with denominators cleared. -/
theorem krausLocalFilters_snd_mul_eq_iff {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 2)
    {a : R} (ha : a ^ 2 = 1) :
    (krausLocalFilters p 1 a).2 * (1 - C a * X) =
      1 - C (p + 1 : R) * X + C (p : R) * X ^ 2 ↔
      (p + 1) * (a - 1) = 0 := by
  rw [← sub_eq_zero, krausLocalFilters_one_of_ne_two hp]
  have h : (C a) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hd :
      (1 - C (p + 1 - a) * X) * (1 - C a * X) -
        (1 - C (p + 1 : R) * X + C (p : R) * X ^ 2) =
      C ((p + 1) * (a - 1)) * X ^ 2 := by
    simp only [map_mul, map_sub, map_add, map_one]
    linear_combination -X ^ 2 * h
  rw [hd]
  constructor
  · intro he
    simpa only [coeff_C_mul_X_pow, ite_true, coeff_zero] using
      congrArg (fun F : R[X] => F.coeff 2) he
  · intro he
    simp [he]

end TauCeti
