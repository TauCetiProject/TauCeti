/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic.FieldSimp

/-!
# Cubic normal forms and the elementary symmetric functions of the roots of a split cubic

A polynomial of degree at most three is `C a * X ^ 3 + C b * X ^ 2 + C c * X + C d` for its own
coefficients; this is the inverse half of Mathlib's `Cubic.equiv`, stated for the polynomial
itself rather than its degree-bounded subtype.

A product `(X - a)(X - b)(X - c)` of three monic linear factors determines the elementary
symmetric functions of `a, b, c`: by Vieta's formulas they are, up to sign, its coefficients.
This file records the resulting comparison of two such factorisations over any commutative ring,
using Mathlib's expansion `Cubic.prod_X_sub_C_eq`.

## Main results

* `Polynomial.eq_cubic_of_natDegree_le_three` and `Polynomial.Monic.eq_X_pow_three_add`: the normal
  form `a * X ^ 3 + b * X ^ 2 + c * X + d` of a polynomial of degree at most three, and
  `X ^ 3 + a * X ^ 2 + b * X + c` of a monic cubic.
* `Polynomial.eval_eq_coeff_of_natDegree_le_three`,
  `Polynomial.eval_derivative_eq_coeff_of_natDegree_le_three`,
  `Polynomial.eval_derivative_derivative_eq_coeff_of_natDegree_le_three` and
  `Polynomial.eval_derivative_derivative_derivative_eq_coeff_of_natDegree_le_three`: a polynomial
  of degree at most three and its first three derivatives in terms of its coefficients.
* `Polynomial.eval_derivative_eq_of_natDegree_le_three`: over a field with `6 ≠ 0`, the slope of
  such a polynomial at `u` in terms of its values and second derivatives at `u` and at `v ≠ u`.
* `TauCeti.Polynomial.add_add_eq_and_mul_add_mul_add_mul_eq`: if
  `(X - a)(X - b)(X - c) = (X - a')(X - b')(X - c')`, then `a + b + c = a' + b' + c'` and
  `ab + ac + bc = a'b' + a'c' + b'c'`.
* `Cubic.map_a`, `Cubic.map_b`, `Cubic.map_c`, `Cubic.map_d` and `Cubic.discr_map`: mapping the
  coefficients of a cubic along a ring homomorphism maps its coefficients and its discriminant.
* `Cubic.instFinite`: a cubic is its four coefficients (`Cubic.equivProd`), so there are finitely
  many cubics over a finite ring, and `Nat.card_cubic`: there are `q⁴` cubics over a type with
  `q` elements.
* `Cubic.ncard_setOf_mem`: the number of cubics whose coefficients lie in prescribed sets is the
  product of the sizes of these sets.
* `Cubic.map_map`: successive coefficient maps agree with mapping along the composite ring
  homomorphism.
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A polynomial of degree at most three is `C a * X ^ 3 + C b * X ^ 2 + C c * X + C d` for its own
coefficients `a`, `b`, `c`, `d`. -/
theorem eq_cubic_of_natDegree_le_three {p : R[X]} (h : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) :=
  (congrArg Subtype.val (Cubic.equiv.apply_symm_apply ⟨p, natDegree_le_iff_degree_le.mp h⟩)).symm

/-- A monic polynomial of degree three is `X ^ 3 + C a * X ^ 2 + C b * X + C c` for its own
coefficients `a`, `b`, `c`. -/
theorem Monic.eq_X_pow_three_add {g : R[X]} (hmonic : g.Monic) (hdeg : g.natDegree = 3) :
    g = X ^ 3 + C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have h := eq_cubic_of_natDegree_le_three hdeg.le
  rwa [show g.coeff 3 = 1 from hdeg ▸ hmonic.coeff_natDegree, C_1, one_mul] at h

section CommSemiring

variable {R : Type*} [CommSemiring R] {p : R[X]}

/-- A polynomial of degree at most three, evaluated through its coefficients. -/
theorem eval_eq_coeff_of_natDegree_le_three (hp : p.natDegree ≤ 3) (y : R) :
    p.eval y = p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 := by
  conv_lhs => rw [eq_cubic_of_natDegree_le_three hp]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- The derivative of a polynomial of degree at most three, evaluated through its coefficients. -/
theorem eval_derivative_eq_coeff_of_natDegree_le_three (hp : p.natDegree ≤ 3) (y : R) :
    p.derivative.eval y = p.coeff 1 + 2 * p.coeff 2 * y + 3 * p.coeff 3 * y ^ 2 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, derivative_add, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  push_cast
  ring

/-- The second derivative of a polynomial of degree at most three, evaluated through its
coefficients. -/
theorem eval_derivative_derivative_eq_coeff_of_natDegree_le_three (hp : p.natDegree ≤ 3)
    (y : R) : p.derivative.derivative.eval y = 2 * p.coeff 2 + 6 * p.coeff 3 * y := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, derivative_add, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  push_cast
  ring

/-- The third derivative of a polynomial of degree at most three is the constant
`6 * p.coeff 3`. -/
theorem eval_derivative_derivative_derivative_eq_coeff_of_natDegree_le_three
    (hp : p.natDegree ≤ 3) (y : R) : p.derivative.derivative.derivative.eval y = 6 * p.coeff 3 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, derivative_add, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  push_cast
  ring

end CommSemiring

/-- The slope at `u` of a polynomial of degree at most three, over a field in which `6 ≠ 0`, in
terms of its values and its second derivatives at `u` and at another point `v`. -/
theorem eval_derivative_eq_of_natDegree_le_three {K : Type*} [Field K] (h6 : (6 : K) ≠ 0)
    {p : K[X]} (hp : p.natDegree ≤ 3) {u v : K} (huv : u ≠ v) :
    p.derivative.eval u = (p.eval v - p.eval u) / (v - u) -
      (v - u) / 3 * p.derivative.derivative.eval u -
      (v - u) / 6 * p.derivative.derivative.eval v := by
  have h3 : (3 : K) ≠ 0 := fun h ↦ h6 (by rw [show (6 : K) = 2 * 3 by norm_num, h, mul_zero])
  have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  rw [eval_eq_coeff_of_natDegree_le_three hp, eval_eq_coeff_of_natDegree_le_three hp,
    eval_derivative_eq_coeff_of_natDegree_le_three hp,
    eval_derivative_derivative_eq_coeff_of_natDegree_le_three hp,
    eval_derivative_derivative_eq_coeff_of_natDegree_le_three hp]
  field_simp
  ring

end Polynomial

namespace Cubic

/-- The four coefficients of a cubic in descending degree, including a possibly zero
leading coefficient. -/
def equivProd (R : Type*) : Cubic R ≃ R × R × R × R where
  toFun P := (P.a, P.b, P.c, P.d)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivProd_apply (R : Type*) (P : Cubic R) :
    equivProd R P = (P.a, P.b, P.c, P.d) := (rfl)

@[simp] theorem equivProd_symm_apply (R : Type*) (x : R × R × R × R) :
    (equivProd R).symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ := (rfl)

/-- Over a finite ring there are finitely many cubics. -/
instance instFinite (R : Type*) [Finite R] : Finite (Cubic R) :=
  .of_equiv _ (equivProd R).symm

end Cubic

/-- There are `q⁴` cubics over a type with `q` elements: a cubic is its four coefficients. -/
@[simp]
theorem Nat.card_cubic (R : Type*) : Nat.card (Cubic R) = Nat.card R ^ 4 := by
  rw [Nat.card_congr (Cubic.equivProd R), Nat.card_prod, Nat.card_prod, Nat.card_prod]
  ring

/-- The cubics whose four coefficients lie in prescribed sets `A`, `B`, `C` and `D` number
`#A · #B · #C · #D`. -/
theorem Cubic.ncard_setOf_mem {R : Type*} (A B C D : Set R) :
    {P : Cubic R | P.a ∈ A ∧ P.b ∈ B ∧ P.c ∈ C ∧ P.d ∈ D}.ncard =
      A.ncard * B.ncard * C.ncard * D.ncard := by
  have h : {P : Cubic R | P.a ∈ A ∧ P.b ∈ B ∧ P.c ∈ C ∧ P.d ∈ D} =
      Cubic.equivProd R ⁻¹' (A ×ˢ B ×ˢ C ×ˢ D) := by
    ext P
    simp
  rw [h, Set.ncard_preimage_of_injective_subset_range (Cubic.equivProd R).injective (by simp),
    Set.ncard_prod, Set.ncard_prod, Set.ncard_prod, mul_assoc, mul_assoc]

namespace Cubic

section Map

variable {R S : Type*}

section Semiring

variable [Semiring R] [Semiring S] (φ : R →+* S) (P : Cubic R)

/-- The `X ^ 3` coefficient of `P.map φ` is `φ` applied to that of `P`. -/
@[simp]
theorem map_a : (P.map φ).a = φ P.a :=
  rfl

/-- The `X ^ 2` coefficient of `P.map φ` is `φ` applied to that of `P`. -/
@[simp]
theorem map_b : (P.map φ).b = φ P.b :=
  rfl

/-- The `X` coefficient of `P.map φ` is `φ` applied to that of `P`. -/
@[simp]
theorem map_c : (P.map φ).c = φ P.c :=
  rfl

/-- The constant coefficient of `P.map φ` is `φ` applied to that of `P`. -/
@[simp]
theorem map_d : (P.map φ).d = φ P.d :=
  rfl

/-- Mapping a cubic given by its coefficients applies `φ` to each coefficient. -/
@[simp]
theorem map_mk (a b c d : R) : (⟨a, b, c, d⟩ : Cubic R).map φ = ⟨φ a, φ b, φ c, φ d⟩ :=
  rfl

/-- Mapping a cubic's coefficients along two ring homomorphisms agrees with mapping along their
composition. -/
@[simp]
theorem map_map {T : Type*} [Semiring T] (ψ : S →+* T) : (P.map φ).map ψ = P.map (ψ.comp φ) := by
  ext <;> simp only [map_a, map_b, map_c, map_d, RingHom.comp_apply]

end Semiring

/-- The discriminant commutes with mapping the coefficients along a ring homomorphism. -/
@[simp]
theorem discr_map [Ring R] [Ring S] (φ : R →+* S) (P : Cubic R) :
    (P.map φ).discr = φ P.discr := by
  simp [discr, map_ofNat]

end Map

end Cubic

namespace TauCeti.Polynomial

variable {R : Type*} [CommRing R]

/-- Equal products of three monic linear factors have the same first and second elementary
symmetric functions of their roots. -/
theorem add_add_eq_and_mul_add_mul_add_mul_eq {a b c a' b' c' : R}
    (h : (X - C a) * (X - C b) * (X - C c) = (X - C a') * (X - C b') * (X - C c')) :
    a + b + c = a' + b' + c' ∧ a * b + a * c + b * c = a' * b' + a' * c' + b' * c' := by
  rw [Cubic.prod_X_sub_C_eq, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at h
  simp only [Cubic.mk.injEq, true_and, neg_inj] at h
  exact ⟨h.1, h.2.1⟩

end TauCeti.Polynomial
