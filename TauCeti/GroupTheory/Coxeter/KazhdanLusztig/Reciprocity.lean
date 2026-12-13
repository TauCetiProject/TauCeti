/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RPolynomial

/-!
# Reciprocal symmetry of R-polynomials

On a Bruhat interval of length difference `d`, the bounded reciprocal of an R-polynomial
is its product with `(-1)^d`. Thus its coefficients in complementary degrees differ by
this sign. The bounded reciprocal is Mathlib's `Polynomial.reflect`; the degree theorem
ensures that it represents `q^d R(1/q)` without negative powers.

The result is proved for every family satisfying `TauCeti.RConditions`, then specialized
to `CoxeterSystem.rPolynomial`. This symmetry is used when converting identities in the
Laurent-polynomial Hecke algebra into polynomial convolution identities.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Proposition 5.1.3.
-/

public section

open Polynomial

namespace TauCeti.RConditions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {R : W → W → ℤ[X]} (hR : TauCeti.RConditions cs R)

include hR

/-- The first summand of an ascent recursion has the same reciprocal sign as the whole
R-polynomial: its two endpoints have length difference two less, or it vanishes. -/
private theorem reflect_ascent_first {u v : W} {i : B}
    (hi : cs.IsRightDescent v i) (hu : ¬cs.IsRightDescent u i)
    (ih : ∀ a, cs.BruhatLE a (v * cs.simple i) →
      reflect (cs.length (v * cs.simple i) - cs.length a) (R a (v * cs.simple i)) =
        (-1 : ℤ[X]) ^ (cs.length (v * cs.simple i) - cs.length a) * R a (v * cs.simple i)) :
    reflect (cs.length v - cs.length u) (X * R (u * cs.simple i) (v * cs.simple i)) =
      (-1 : ℤ[X]) ^ (cs.length v - cs.length u) *
        (X * R (u * cs.simple i) (v * cs.simple i)) := by
  by_cases h : cs.BruhatLE (u * cs.simple i) (v * cs.simple i)
  · have hv := cs.isRightDescent_iff.mp hi
    have hul := cs.not_isRightDescent_iff.mp hu
    have hle := h.length_le
    have hd : cs.length v - cs.length u =
        2 + (cs.length (v * cs.simple i) - cs.length (u * cs.simple i)) := by omega
    have hx : Polynomial.reflect 2 (X : ℤ[X]) = X := by
      simpa using (reflect_monomial 2 1 (R := ℤ))
    rw [hd, reflect_mul _ _ (by simp) (hR.natDegree h).le, hx, ih _ h]
    simp only [pow_add, neg_one_sq, one_mul]
    ring
  · simp [hR.zero_of_not_bruhatLE _ _ h, reflect_zero]

/-- The second summand in an ascent recursion gains one degree and changes reciprocal sign. -/
private theorem reflect_ascent_second {u v : W} {i : B}
    (hi : cs.IsRightDescent v i) (hu : ¬cs.IsRightDescent u i) (huv : cs.BruhatLE u v)
    (ih : reflect (cs.length (v * cs.simple i) - cs.length u) (R u (v * cs.simple i)) =
      (-1 : ℤ[X]) ^ (cs.length (v * cs.simple i) - cs.length u) * R u (v * cs.simple i)) :
    reflect (cs.length v - cs.length u) ((X - 1) * R u (v * cs.simple i)) =
      (-1 : ℤ[X]) ^ (cs.length v - cs.length u) *
        ((X - 1) * R u (v * cs.simple i)) := by
  have hsub := huv.bruhatLE_mul_simple hu
  have hle := hsub.length_le
  have hv := cs.isRightDescent_iff.mp hi
  have hd : cs.length v - cs.length u =
      1 + (cs.length (v * cs.simple i) - cs.length u) := by omega
  rw [hd, reflect_mul _ _ (by simpa using (natDegree_X_sub_C_le (1 : ℤ))) (hR.natDegree hsub).le,
    reflect_sub, reflect_one_X, reflect_one, ih]
  simp only [pow_one]
  rw [pow_add, pow_one]
  ring

/-- On a Bruhat interval, `q^d R(1/q) = (-1)^d R(q)`, where `d` is the length difference.
The degree bound makes `Polynomial.reflect` the bounded polynomial reciprocal.
The identity also holds outside Bruhat order, where the R-polynomial vanishes. -/
theorem reflect {u v : W} :
    Polynomial.reflect (cs.length v - cs.length u) (R u v) =
      (-1 : ℤ[X]) ^ (cs.length v - cs.length u) * R u v := by
  by_cases huv : cs.BruhatLE u v
  · induction v using cs.induction_on_rightDescent generalizing u with
    | one =>
      obtain rfl := cs.bruhatLE_one_iff.mp huv
      simp [hR.diagonal, Polynomial.reflect_one]
    | step v i hi ih =>
      by_cases hu : cs.IsRightDescent u i
      · have hus := cs.isRightDescent_iff_not_isRightDescent_mul.mp hu
        have hsub := (huv.mul_simple_of_isRightDescent i hi).bruhatLE_mul_simple hus
        have hv := cs.isRightDescent_iff.mp hi
        have hul := cs.isRightDescent_iff.mp hu
        have hd : cs.length v - cs.length u =
            cs.length (v * cs.simple i) - cs.length (u * cs.simple i) := by omega
        rw [hR.descent u v i hi hu, hd]
        exact ih hsub
      · have hfirst := hR.reflect_ascent_first hi hu (fun _ h => ih h)
        have hsecond := hR.reflect_ascent_second hi hu huv (ih (huv.bruhatLE_mul_simple hu))
        rw [hR.ascent u v i hi hu, reflect_add, hfirst, hsecond, mul_add]
  · simp [hR.zero_of_not_bruhatLE _ _ huv, reflect_zero]

/-- Coefficients in complementary degrees of an R-polynomial differ by the parity sign
of the length difference. -/
theorem coeff_compl {u v : W} {k : ℕ}
    (hk : k ≤ cs.length v - cs.length u) :
    (R u v).coeff (cs.length v - cs.length u - k) =
      (-1 : ℤ) ^ (cs.length v - cs.length u) * (R u v).coeff k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (hR.reflect (u := u) (v := v))
  have hc : (-1 : ℤ[X]) ^ (cs.length v - cs.length u) =
      C ((-1 : ℤ) ^ (cs.length v - cs.length u)) := by simp
  simpa only [coeff_reflect, revAt_le hk, hc, coeff_C_mul] using h

end TauCeti.RConditions

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Reciprocal symmetry of the R-polynomials, including their zero values outside Bruhat order. -/
theorem reflect_rPolynomial {u v : W} :
    Polynomial.reflect (cs.length v - cs.length u) (cs.rPolynomial u v) =
      (-1 : ℤ[X]) ^ (cs.length v - cs.length u) * cs.rPolynomial u v :=
  cs.rConditions_rPolynomial.reflect

end CoxeterSystem
