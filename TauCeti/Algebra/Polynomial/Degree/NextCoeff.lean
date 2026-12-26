/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Coeff.Basic

/-!
# The subleading coefficient of products, powers and composites

Over a ring without zero divisors, the subleading coefficient `nextCoeff` (the coefficient of
`X ^ (natDegree p - 1)`) of a product, a power and a composite is determined by the leading and
subleading coefficients of the factors. Mathlib has the monic cases
`Polynomial.Monic.nextCoeff_mul` and `Polynomial.Monic.nextCoeff_pow`; here the factors are
arbitrary.

For composites the formula needs the inner polynomial to have degree at least `2`: for
`A = X ^ 2 + X` and `B = X + 1`, the subleading coefficient of `A.comp B = X ^ 2 + 3 X + 2` is `3`,
while the formula below gives `2`. The formula is the computation behind centred decompositions
`g ∘ h` of a polynomial, whose right component `h` may be normalized to have no subleading term.

## Main results

* `Polynomial.nextCoeff_mul`: `nextCoeff (p * q) = lc p · nextCoeff q + nextCoeff p · lc q`.
* `Polynomial.nextCoeff_pow`: `nextCoeff (p ^ n) = n · lc p ^ (n - 1) · nextCoeff p`.
* `Polynomial.nextCoeff_X_sub_C_pow`: `nextCoeff ((X - C a) ^ n) = -(n * a)`, over any ring.
* `Polynomial.nextCoeff_X_sq_sub_C_mul_X_add_C_pow`:
  `nextCoeff ((X ^ 2 - C b * X + C c) ^ n) = -(n * b)`, over any ring.
* `Polynomial.nextCoeff_comp`: for `2 ≤ natDegree B`,
  `nextCoeff (A.comp B) = lc A · deg A · lc B ^ (deg A - 1) · nextCoeff B`.

## References

A. Schinzel, *Polynomials with special regard to reducibility*, Encyclopedia of Mathematics and
its Applications 77, Cambridge University Press, 2000, §1.3.

B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
`POLY/Composition/CommutingCenter.lean`, is a prior formalization of the subleading coefficient
of a composite and of centred decompositions, in other forms.
-/

public section

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R] [NoZeroDivisors R]

/-- The subleading coefficient of a product over a ring without zero divisors. -/
theorem nextCoeff_mul (p q : R[X]) :
    (p * q).nextCoeff = p.leadingCoeff * q.nextCoeff + p.nextCoeff * q.leadingCoeff := by
  simp only [← coeff_one_reverse, reverse_mul_of_domain, mul_coeff_one, coeff_zero_reverse]

end Semiring

section CommSemiring

variable [CommSemiring R] [NoZeroDivisors R]

/-- The subleading coefficient of a power over a ring without zero divisors. -/
theorem nextCoeff_pow (p : R[X]) (n : ℕ) :
    (p ^ n).nextCoeff = n * p.leadingCoeff ^ (n - 1) * p.nextCoeff := by
  induction n with
  | zero => rw [pow_zero, ← C_1, nextCoeff_C_eq_zero]; simp
  | succ n ih =>
    rw [pow_succ, nextCoeff_mul, ih, leadingCoeff_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- The subleading coefficient of a composite `A.comp B` whose inner polynomial `B` has degree at
least `2`. For constant `A` both sides vanish. -/
theorem nextCoeff_comp (A : R[X]) {B : R[X]} (hB : 2 ≤ B.natDegree) :
    (A.comp B).nextCoeff =
      A.leadingCoeff * A.natDegree * B.leadingCoeff ^ (A.natDegree - 1) * B.nextCoeff := by
  obtain hA | hA := Nat.eq_zero_or_pos A.natDegree
  · rw [eq_C_of_natDegree_eq_zero hA, C_comp, nextCoeff_C_eq_zero]
    simp
  set d := A.natDegree
  set e := B.natDegree
  have hsplit : A.comp B = C A.leadingCoeff * B ^ d + A.eraseLead.comp B := by
    conv_lhs => rw [← A.eraseLead_add_C_mul_X_pow]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    ring
  have hlow : (A.eraseLead.comp B).natDegree < d * e - 1 := by
    rw [natDegree_comp]
    have hlt : (d - 1) * e < d * e - 1 := by
      rw [Nat.sub_one_mul]
      have := Nat.le_mul_of_pos_left e hA
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right e A.eraseLead_natDegree_le) hlt
  have hde : 0 < d * e := Nat.mul_pos hA (by omega)
  -- The subleading coefficient of `B ^ d` sits in degree `d * e - 1`.
  have hlead : (B ^ d).nextCoeff = (B ^ d).coeff (d * e - 1) := by
    rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_pow]), natDegree_pow]
  -- Only the leading term `C (lc A) * B ^ d` of `A.comp B` reaches degree `d * e - 1`.
  have hcomp : (A.comp B).nextCoeff = A.leadingCoeff * (B ^ d).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_comp]), natDegree_comp, hsplit, hlead,
      coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlow, add_zero]
  rw [hcomp, nextCoeff_pow]
  ring

end CommSemiring

/-- The subleading coefficient of `(X - a) ^ n` is `-(n * a)`. -/
@[simp]
theorem nextCoeff_X_sub_C_pow [Ring R] (a : R) (n : ℕ) :
    ((X - C a) ^ n).nextCoeff = -(n * a) := by
  rw [(monic_X_sub_C a).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg]

/-- The subleading coefficient of `(X ^ 2 - b X + c) ^ n` is `-(n * b)`. -/
@[simp]
theorem nextCoeff_X_sq_sub_C_mul_X_add_C_pow [Ring R] (b c : R) (n : ℕ) :
    ((X ^ 2 - C b * X + C c) ^ n).nextCoeff = -(n * b) := by
  nontriviality R
  have hdeg : (X ^ 2 - C b * X + C c).natDegree = 2 := by compute_degree!
  have h : (X ^ 2 - C b * X + C c).nextCoeff = -b := by
    simp [nextCoeff_of_natDegree_pos, hdeg]
  rw [(monic_X_sq_sub_C_mul_X_add_C b c).nextCoeff_pow, h, nsmul_eq_mul, mul_neg]

end Polynomial
