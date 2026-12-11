/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Coefficients and evaluation of polynomial modules

This file records facts on the polynomial module `PolynomialModule R M` of an `R`-module `M`.

* The coefficients of `s • x` are those of `x` multiplied by `s`, for every commutative semiring
  `S` acting on `M` (`PolynomialModule.coeff_smul`).
* The action of `R[X]` has a top coefficient formula: if the coefficients of `f : R[X]` above `l`
  kill `x : PolynomialModule R M` and the coefficients of `x` above `d` vanish, the coefficient of
  `f • x` in degree `l + d` is `f.coeff l • x.coeff d`
  (`PolynomialModule.coeff_smul_add_of_forall_lt`). This is the polynomial-module form of
  Mathlib's `Polynomial.coeff_mul_add_eq_of_natDegree_le`, with the weaker hypothesis on `f` that
  its coefficients above `l` kill `x` rather than vanish.
* For a commutative ring `R`, the polynomial module `PolynomialModule R R` is identified with the
  polynomial ring `R[X]` by `PolynomialModule.equivPolynomial`, and the identification is
  compatible with evaluation at a point `t : R` (`PolynomialModule.eval_equivPolynomial`), the
  `eval` form of Mathlib's `PolynomialModule.aeval_equivPolynomial`.
-/

public section

open scoped Polynomial

namespace PolynomialModule

variable {R : Type*} [CommRing R]

section Coeff

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The coefficients of `s • x` are those of `x` multiplied by `s`. -/
@[simp]
theorem coeff_smul {S : Type*} [CommSemiring S] [Module S M] (s : S) (x : PolynomialModule R M) :
    (s • x).coeff = s • x.coeff :=
  rfl

/-- If the coefficients of `f` above `l` kill `x` and the coefficients of `x` above `d` vanish, the
coefficient of `f • x` in degree `l + d` is `f.coeff l • x.coeff d`. -/
theorem coeff_smul_add_of_forall_lt {f : R[X]} {x : PolynomialModule R M} {l d : ℕ}
    (hf : ∀ i, l < i → f.coeff i • x = 0) (hx : ∀ j, d < j → x.coeff j = 0) :
    (f • x).coeff (l + d) = f.coeff l • x.coeff d := by
  -- This follows the top-coefficient step in the proof of Mathlib's
  -- `Polynomial.eq_zero_of_mul_eq_zero_of_smul`.
  rw [smul_apply, Finset.sum_eq_single (l, d) _ (by simp)]
  rintro ⟨i, j⟩ hij hne
  rw [Finset.mem_antidiagonal] at hij
  obtain hi | rfl | hi := lt_trichotomy i l
  · rw [hx j (by lia), smul_zero]
  · exact absurd (by simp only [Prod.mk.injEq, true_and]; lia) hne
  · simpa using congr($(hf i hi).coeff j)

end Coeff

/-- **Evaluation commutes with `equivPolynomial`.** Evaluating the polynomial named by an element
`q` of `PolynomialModule R R` at `t` is evaluating `q` itself at `t`. -/
@[simp]
theorem eval_equivPolynomial (q : PolynomialModule R R) (t : R) :
    (equivPolynomial q).eval t = eval t q := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_equivPolynomial, Algebra.linearMap_self,
    eval_map', LinearMap.id_apply]

end PolynomialModule
