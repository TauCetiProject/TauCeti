/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Irreducible

/-!
# Irreducibility of bivariate quadratics

`TauCeti.irreducible_X_zero_sq_add_X_one_sq_add_C` proves that `x² + y² + c` is irreducible
over a domain when `2` and `c` are nonzero.
-/

public section

open scoped Polynomial
open MvPolynomial

namespace TauCeti

variable (k : Type*) [CommRing k]

/-- The polynomial `x² + y² + c`, `c ≠ 0`, is irreducible over a domain in which `2 ≠ 0`. -/
theorem irreducible_X_zero_sq_add_X_one_sq_add_C [IsDomain k] (h2 : (2 : k) ≠ 0) {c : k}
    (hc : c ≠ 0) : Irreducible (X 0 ^ 2 + X 1 ^ 2 + C c : MvPolynomial (Fin 2) k) := by
  -- As a monic quadratic in `y` over `k[x]`, a factorization gives a root `a ∈ k[x]` with
  -- `a² + x² + c = 0`. Then `a a′ = -x`, so `a` divides `c` and is constant, against the degree.
  set g : k[X][X] :=
    Polynomial.X ^ 2 - Polynomial.C (-(Polynomial.X ^ 2 + Polynomial.C c))
  have hirr : Irreducible g := by
    apply Polynomial.irreducible_X_sq_sub_C_iff_of_isDomain.2
    rintro ⟨a, ha⟩
    have ha : a ^ 2 + (Polynomial.X ^ 2 + Polynomial.C c) = 0 := by
      rw [sq, ← ha, neg_add_cancel]
    have hda : a * Polynomial.derivative a = -Polynomial.X := by
      have h := congrArg Polynomial.derivative ha
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_zero,
        Polynomial.derivative_sq, Polynomial.derivative_X] at h
      have h2' : (Polynomial.C 2 : k[X]) ≠ 0 := Polynomial.C_ne_zero.2 h2
      exact mul_left_cancel₀ h2' (by linear_combination h)
    have hac : a ∣ Polynomial.C c :=
      ⟨-a + Polynomial.derivative a * Polynomial.X, by
        linear_combination ha - Polynomial.X * hda⟩
    have ha0 : a.natDegree = 0 := by
      simpa using Polynomial.natDegree_le_of_dvd hac (Polynomial.C_ne_zero.2 hc)
    have h := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left ha)
    rw [Polynomial.natDegree_pow, ha0, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_pow_add_C] at h
    omega
  have hf : (X 0 ^ 2 + X 1 ^ 2 + C c : MvPolynomial (Fin 2) k) =
      Polynomial.Bivariate.equivMvPolynomial k g := by
    simp only [g, map_sub, map_neg, map_add, map_pow, Polynomial.Bivariate.equivMvPolynomial_X,
      Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_C_C]
    ring
  rw [hf]
  exact (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial k)).mpr hirr

end TauCeti
