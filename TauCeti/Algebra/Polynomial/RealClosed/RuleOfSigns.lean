/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.SignVariations
public import TauCeti.Algebra.Polynomial.RuleOfSigns.Parity
public import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-! # Descartes' rule of signs over a real closed field

Over a real closed field `R`, Descartes' rule of signs is exact up to an even number: the number
`Polynomial.signVariations f` of sign variations in the coefficients of `f` is the number of
positive roots of `f`, counted with multiplicity, plus a nonnegative even number
(`Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`). Mathlib's
`Polynomial.roots_countP_pos_le_signVariations` gives the inequality over every ordered ring;
over a real closed field the difference is even because both numbers have the parity read off
the signs of the lowest nonzero and the leading coefficient
(`Polynomial.even_countP_pos_roots_iff`).

For `f = 0` both numbers are `0`, since `Polynomial.roots 0` is empty by convention. For `f ≠ 0`
the parity of the positive roots comes from splitting off the linear factors: `f` is the product
of the `X - a` over its roots `a` with a polynomial `q` without roots, which over a real closed
field has the sign of its leading coefficient everywhere, in particular at `0`. So
`sign (trailingCoeff f) * sign (leadingCoeff f) = (-1) ^ m`, with `m` the number of positive
roots (`Polynomial.sign_trailingCoeff_mul_sign_leadingCoeff`).

Over `ℚ` the parity fails: `X ^ 2 - 2` has one sign variation and no positive rational root.

## References

* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Theorem 2.33.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.5.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Over a real closed field, the lowest nonzero and the leading coefficient of `f ≠ 0` have
signs whose product is `(-1) ^ m`, with `m` the number of positive roots of `f`, counted with
multiplicity. -/
theorem sign_trailingCoeff_mul_sign_leadingCoeff {f : R[X]} (hf : f ≠ 0) :
    SignType.sign f.trailingCoeff * SignType.sign f.leadingCoeff =
      (-1) ^ f.roots.countP (0 < ·) := by
  obtain ⟨q, hfq, -, hq⟩ := exists_prod_multiset_X_sub_C_mul f
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hf (by simpa using hfq.symm)
  -- The cofactor `q` has no roots, so its sign at `0` is that of its leading coefficient.
  have hqx (x : R) : q.eval x ≠ 0 := fun hx => by
    simpa [hq] using (mem_roots hq0).mpr hx
  have htc : SignType.sign q.trailingCoeff = SignType.sign q.leadingCoeff := by
    rw [trailingCoeff_eq_coeff_zero (by simpa [coeff_zero_eq_eval_zero] using hqx 0),
      coeff_zero_eq_eval_zero, sign_eval_eq_sign_leadingCoeff_of_forall_eval_ne_zero q hqx]
  have hlc : SignType.sign q.leadingCoeff ≠ 0 := sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)
  have htf := congrArg trailingCoeff hfq
  have hlf := congrArg leadingCoeff hfq
  rw [trailingCoeff_mul] at htf
  rw [leadingCoeff_mul, (monic_multisetProd_X_sub_C _).leadingCoeff, one_mul] at hlf
  rw [← htf, ← hlf, sign_mul, sign_trailingCoeff_multiset_prod_X_sub_C, htc, mul_assoc]
  generalize SignType.sign q.leadingCoeff = s at hlc ⊢
  cases s <;> simp_all

/-- Over a real closed field, the number of positive roots of `f ≠ 0`, counted with multiplicity,
is even exactly when the lowest nonzero coefficient and the leading coefficient of `f` have the
same sign. -/
theorem even_countP_pos_roots_iff {f : R[X]} (hf : f ≠ 0) :
    Even (f.roots.countP (0 < ·)) ↔
      SignType.sign f.trailingCoeff = SignType.sign f.leadingCoeff := by
  have ht : SignType.sign f.trailingCoeff ≠ 0 := sign_ne_zero.mpr (trailingCoeff_ne_zero.mpr hf)
  have hl : SignType.sign f.leadingCoeff ≠ 0 := sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  rw [← neg_one_pow_eq_one_iff_even (by decide : (-1 : SignType) ≠ 1),
    ← sign_trailingCoeff_mul_sign_leadingCoeff hf]
  generalize SignType.sign f.trailingCoeff = s at ht ⊢
  generalize SignType.sign f.leadingCoeff = t at hl ⊢
  cases s <;> cases t <;> simp_all

/-- **Descartes' rule of signs.** Over a real closed field, the number of sign variations in the
coefficients of `f` is the number of positive roots of `f`, counted with multiplicity, plus a
nonnegative even number. For `f = 0` both numbers are `0`, since `Polynomial.roots 0` is empty by
convention. -/
theorem exists_signVariations_eq_countP_pos_add_two_mul (f : R[X]) :
    ∃ k : ℕ, f.signVariations = f.roots.countP (0 < ·) + 2 * k := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ : Even (f.signVariations - f.roots.countP (0 < ·)) := by
    rw [Nat.even_sub (roots_countP_pos_le_signVariations f),
      even_signVariations_iff_sign_trailingCoeff_eq_sign_leadingCoeff, even_countP_pos_roots_iff hf]
  have := roots_countP_pos_le_signVariations f
  exact ⟨k, by omega⟩

/-- Over a real closed field, a polynomial whose coefficients have exactly one sign variation has
exactly one positive root, counted with multiplicity; in particular that root is simple. -/
theorem countP_pos_roots_eq_one_of_signVariations_eq_one {f : R[X]} (hf : f.signVariations = 1) :
    f.roots.countP (0 < ·) = 1 := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul f
  omega

end Polynomial
