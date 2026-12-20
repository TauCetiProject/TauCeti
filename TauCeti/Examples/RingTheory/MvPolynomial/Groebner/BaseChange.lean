/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Reducing the Gröbner basis `{x + y}` modulo `2`

Take the lexicographic order with `x > y` on `R[x, y]`, where `x = X 0` and `y = X 1`. Over every
nontrivial commutative ring `R`, the monic polynomial `x + y` alone is a reduced monic Gröbner
basis of the ideal it generates. Reducing the coefficients of `ℤ[x, y]` modulo `2` is not
injective, but `MonomialOrder.IsReducedGroebnerBasis.map` still applies: it carries this basis
over `ℤ` to the reduced monic Gröbner basis `{x + y}` of the extended ideal of `(ZMod 2)[x, y]`.

The polynomial `2x + y` shows that without unit leading coefficients the coefficient map need not
preserve leading exponents. Over `ℤ` its leading exponent is that of `x`; modulo `2` its leading
coefficient vanishes, and the leading exponent of its image `y` is that of `y`.

## Main results

* `TauCeti.isReducedGroebnerBasis_X_zero_add_X_one`: `{x + y}` is a reduced monic Gröbner basis of
  the ideal `(x + y)`, over every nontrivial commutative ring.
* `TauCeti.isReducedGroebnerBasis_map_intCastRingHom_X_zero_add_X_one`: its image modulo `2` is a
  reduced monic Gröbner basis of the extension of `(x + y)` to `(ZMod 2)[x, y]`.
* `TauCeti.lex_degree_C_two_mul_X_zero_add_X_one` and
  `TauCeti.lex_degree_map_intCastRingHom_C_two_mul_X_zero_add_X_one`: the leading exponent of
  `2x + y` over `ℤ` is that of `x`, and that of its image modulo `2` is that of `y`.
-/

public section

namespace TauCeti

open MvPolynomial MonomialOrder

/-- `y ≺ x` for the lexicographic order on `R[x, y]`. -/
private theorem lex_degree_X_one_lt_degree_X_zero {R : Type*} [CommRing R] [Nontrivial R] :
    lex.degree (X 1 : MvPolynomial (Fin 2) R) ≺[lex] lex.degree (X 0 : MvPolynomial (Fin 2) R) := by
  rw [lex.degree_X, lex.degree_X, lex_lt_iff, Finsupp.Lex.single_lt_iff]
  exact zero_lt_one

/-- For the lexicographic order with `x > y`, `{x + y}` is a reduced monic Gröbner basis of the
ideal `(x + y)` of `R[x, y]`, over every nontrivial commutative ring `R`. -/
theorem isReducedGroebnerBasis_X_zero_add_X_one {R : Type*} [CommRing R] [Nontrivial R] :
    lex.IsReducedGroebnerBasis {(X 0 + X 1 : MvPolynomial (Fin 2) R)}
      (Ideal.span {X 0 + X 1}) := by
  have hmonic : lex.Monic (X 0 + X 1 : MvPolynomial (Fin 2) R) :=
    lex.monic_X.add_of_lt lex_degree_X_one_lt_degree_X_zero
  refine ⟨isGroebnerBasis_span_of_isRemainder_sPolynomial_zero (fun g hg _ ↦ ?_) ?_,
    fun g hg ↦ ?_, fun g hg ↦ ?_, ?_⟩
  · rw [Set.mem_singleton_iff.1 hg]
    exact hmonic.isUnit_leadingCoeff
  · rintro _ rfl _ rfl
    rw [sPolynomial_self]
    exact isRemainder_zero_left_iff.2 rfl
  · rw [Set.mem_singleton_iff.1 hg]
    exact hmonic.ne_zero
  · rw [Set.mem_singleton_iff.1 hg]
    exact hmonic
  · rintro _ rfl c _ _ rfl hne
    exact absurd rfl hne

/-- Reducing coefficients modulo `2` carries the reduced Gröbner basis `{x + y}` of `(x + y)` over
`ℤ` to the reduced Gröbner basis `{x + y}` of the extended ideal over `ZMod 2`. -/
theorem isReducedGroebnerBasis_map_intCastRingHom_X_zero_add_X_one :
    lex.IsReducedGroebnerBasis {(X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2))}
      ((Ideal.span {(X 0 + X 1 : MvPolynomial (Fin 2) ℤ)}).map
        (map (Int.castRingHom (ZMod 2)))) := by
  simpa using (isReducedGroebnerBasis_X_zero_add_X_one (R := ℤ)).map (Int.castRingHom (ZMod 2))

/-- Over `ℤ`, the leading exponent of `2x + y` for the lexicographic order is that of `x`. -/
theorem lex_degree_C_two_mul_X_zero_add_X_one :
    lex.degree (C 2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ) = Finsupp.single 0 1 := by
  have h2 : lex.degree (C 2 * X 0 : MvPolynomial (Fin 2) ℤ) = Finsupp.single 0 1 := by
    rw [C_mul_X_eq_monomial, degree_monomial]
    simp
  rw [lex.degree_add_of_lt (by rw [h2, ← lex.degree_X (R := ℤ)]; exact
    lex_degree_X_one_lt_degree_X_zero), h2]

/-- Modulo `2`, the image of `2x + y` is `y`, whose leading exponent is that of `y`. -/
theorem lex_degree_map_intCastRingHom_C_two_mul_X_zero_add_X_one :
    lex.degree (map (Int.castRingHom (ZMod 2)) (C 2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) =
      Finsupp.single 1 1 := by
  have h2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
  rw [map_add, map_mul, map_C, map_X, map_X, h2, C_0, zero_mul, zero_add, lex.degree_X]

end TauCeti
