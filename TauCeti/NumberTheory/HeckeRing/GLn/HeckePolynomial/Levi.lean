/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse.NormalizedReflect
public import TauCeti.Algebra.Polynomial.WeightedProduct
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Ring.Invertible

/-!
# Levi polynomials and the boundary polynomials of `Sp_2n` and `U(n,n)`

At a place `v` with residue cardinality `q`, let `U₀ = 1, U₁, …, Uₙ` be the eigenvalues of the
standard spherical double cosets `Uᵢ = [GLₙ(O) diag(ϖ, …, ϖ, 1, …, 1) GLₙ(O)]` of `GL n`. Scholze
attaches to them the **Levi polynomial**

`P(X) = ∑_{i=0}^n (-1)^i q^{i(i+1)/2} Uᵢ X^i`,

with constant term `1` and integral coefficients, involving no square root of `q`. It is the
reciprocal `Xⁿ P^std(1/X)` of the `GL n` Hecke polynomial `TauCeti.glnHeckePolynomial`, evaluated at
`q X`: passing from `P^std` to `P` twists by the inverse cyclotomic character, so that
`P^std = ∏ (X - yⱼ)` gives `P = ∏ (1 - q yⱼ X)`. When `q` and `Uₙ` are units its coefficient
`c = (-1)^n q^{n(n+1)/2} Uₙ` of `Xⁿ` is a unit, and the **dual Levi polynomial** is the normalized
reflection `P^∨(X) = c⁻¹ Xⁿ P(1/X)`, the polynomial with constant term `1` that factors as
`∏ (1 - (q yⱼ)⁻¹ X)`.

The Siegel parabolic of `Sp_2n` (over a totally real field) and of `U(n,n)` (over a CM field) has
Levi `Res GL n`, and by Scholze's Lemma 5.2.5 the Satake map sends the Hecke polynomial of the
ambient group to the **ambient polynomial**

* `(1 - X) P(X) P^∨(X)`, of degree at most `2n + 1`, for `Sp_2n`;
* `P_v(X) P_{v^c}^∨(q X)`, of degree at most `2n`, for `U(n,n)`, where `P_{v^c}` is formed from
  the eigenvalues at the complex conjugate place `v^c`.

Replacing each `Uᵢ` by `u⁻ⁱ Uᵢ`, that is, twisting the eigenvalues by a character with value
`u⁻¹` at the uniformizer, turns the ambient polynomial into `(1 - X) P(u⁻¹ X) P^∨(u X)`,
respectively `P_v(u⁻¹ X) P_{v^c}^∨(u q X)`: the twisted product `Polynomial.weightedProduct` in
which a Levi factor and its dual carry opposite weights.
This file defines these polynomials and proves their algebra; the comparison with the Satake map
itself needs the Hecke algebras of `Sp_2n` and `U(n,n)` and is not made here.

## Main definitions

* `TauCeti.glnLeviPolynomial n q U`: the Levi polynomial `∑ (-1)^i q^{i(i+1)/2} Uᵢ X^i`.
* `TauCeti.glnLeviDualPolynomial n q U`: its normalized reflection `P^∨`.
* `TauCeti.glnSymplecticAmbientPolynomial n q U`: the polynomial `(1 - X) P P^∨`.
* `TauCeti.glnUnitaryAmbientPolynomial n q U U'`: the polynomial `P_v(X) P_{v^c}^∨(q X)`.

## Main results

* `TauCeti.glnLeviPolynomial_eq_reflect_glnHeckePolynomial_comp`: `P(X) = (Xⁿ P^std(1/X))(q X)`.
* `TauCeti.glnLeviPolynomial_eq_prod_of_glnHeckePolynomial_eq` and
  `TauCeti.glnLeviPolynomial_pow_mul_esymm`: if `P^std = ∏ (X - yⱼ)` then `P = ∏ (1 - q yⱼ X)`; for
  Satake parameters `zⱼ` and `q = s²`, `P = ∏ (1 - s^{n+1} zⱼ X)`.
* `TauCeti.glnLeviDualPolynomial_eq_prod_of_glnHeckePolynomial_eq`: if `P^std = ∏ (X - yⱼ)` then
  `P^∨ = ∏ (1 - (q yⱼ)⁻¹ X)`.
* `TauCeti.normalizedReflect_glnLeviDualPolynomial`: dualising twice gives back `P`.
* `TauCeti.glnLeviPolynomial_pow_mul`, `TauCeti.glnLeviDualPolynomial_pow_mul`: twisting the
  eigenvalues `Uᵢ ↦ cⁱ Uᵢ` substitutes `c X` in `P` and `c⁻¹ X` in `P^∨`.
* `TauCeti.coeff_glnSymplecticAmbientPolynomial_two_mul_add_one` and
  `TauCeti.coeff_glnUnitaryAmbientPolynomial_two_mul`: the top coefficients, `-1` and
  `q^n Uₙ / U'ₙ`; in the unitary case the two signs `(-1)^n` cancel, which corrects the sign in
  Scholze's Lemma 5.2.5(ii)–(iii).
* `TauCeti.glnSymplecticAmbientPolynomial_inv_pow_mul` and
  `TauCeti.glnUnitaryAmbientPolynomial_inv_pow_mul`: the twisted ambient polynomials are twisted
  products.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Lemma 5.2.5 and the polynomials defined after it, and the polynomial `P_v` of §5.4. The
  top coefficient of the unitary ambient polynomial is `+q^n Uₙ / U'ₙ`, since the two degree-`n`
  top coefficients have product sign `(-1)^{2n} = 1`; this corrects the sign stated in
  Lemma 5.2.5(ii)–(iii), pp. 1042–1043.
-/

public section

open Polynomial

namespace TauCeti

section Ring

variable {A : Type*} [Ring A] {n : ℕ}

/-- The **Levi polynomial** `∑_{i=0}^n (-1)^i q^{i(i+1)/2} Uᵢ X^i` of the `GL n` Hecke eigenvalues
`U₀, …, Uₙ` at a place with residue cardinality `q`. For `U₀ = 1` it has constant term `1`; it is
Scholze's polynomial `P_v`: if the Hecke polynomial `TauCeti.glnHeckePolynomial n q U` is
`∏ (X - yⱼ)`, then it is `∏ (1 - q yⱼ X)`
(`TauCeti.glnLeviPolynomial_eq_prod_of_glnHeckePolynomial_eq`).
The exponent `i(i+1)/2` is written `(i + 1).choose 2`. -/
noncomputable def glnLeviPolynomial (n : ℕ) (q : A) (U : Fin (n + 1) → A) : A[X] :=
  ∑ i : Fin (n + 1), C ((-1) ^ (i : ℕ) * q ^ ((i : ℕ) + 1).choose 2 * U i) * X ^ (i : ℕ)

theorem glnLeviPolynomial_def (q : A) (U : Fin (n + 1) → A) :
    glnLeviPolynomial n q U =
      ∑ i : Fin (n + 1), C ((-1) ^ (i : ℕ) * q ^ ((i : ℕ) + 1).choose 2 * U i) * X ^ (i : ℕ) :=
  (rfl)

/-- The coefficient of `X^i` in the Levi polynomial is `(-1)^i q^{i(i+1)/2} Uᵢ`. -/
theorem coeff_glnLeviPolynomial (q : A) (U : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (glnLeviPolynomial n q U).coeff i = (-1) ^ (i : ℕ) * q ^ ((i : ℕ) + 1).choose 2 * U i := by
  rw [glnLeviPolynomial_def, finsetSum_coeff, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hji]) (by simp),
    coeff_C_mul_X_pow, ite_eq_left rfl]

/-- The Levi polynomial has no coefficients beyond degree `n`. -/
theorem coeff_glnLeviPolynomial_of_lt (q : A) (U : Fin (n + 1) → A) {k : ℕ} (hk : n < k) :
    (glnLeviPolynomial n q U).coeff k = 0 := by
  rw [glnLeviPolynomial_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem natDegree_glnLeviPolynomial_le (q : A) (U : Fin (n + 1) → A) :
    (glnLeviPolynomial n q U).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_glnLeviPolynomial_of_lt q U hk

/-- The constant coefficient of the Levi polynomial is `U₀`. -/
@[simp]
theorem coeff_zero_glnLeviPolynomial (q : A) (U : Fin (n + 1) → A) :
    (glnLeviPolynomial n q U).coeff 0 = U 0 := by
  simpa using coeff_glnLeviPolynomial q U 0

/-- The coefficient of `Xⁿ` in the Levi polynomial is `(-1)^n q^{n(n+1)/2} Uₙ`. -/
@[simp]
theorem coeff_glnLeviPolynomial_self (q : A) (U : Fin (n + 1) → A) :
    (glnLeviPolynomial n q U).coeff n = (-1) ^ n * q ^ (n + 1).choose 2 * U (Fin.last n) := by
  simpa using coeff_glnLeviPolynomial q U (Fin.last n)

/-- The Levi polynomial is formed coefficientwise, so a ring homomorphism transports it by
transporting `q` and the `Uᵢ`. -/
@[simp]
theorem map_glnLeviPolynomial {B : Type*} [Ring B] (f : A →+* B) (q : A) (U : Fin (n + 1) → A) :
    (glnLeviPolynomial n q U).map f = glnLeviPolynomial n (f q) fun i ↦ f (U i) := by
  simp [glnLeviPolynomial_def, Polynomial.map_sum]

/-- At rank zero the Levi polynomial is the constant `U₀`. -/
@[simp]
theorem glnLeviPolynomial_zero (q : A) (U : Fin 1 → A) : glnLeviPolynomial 0 q U = C (U 0) := by
  simp [glnLeviPolynomial_def]

/-- At rank one the Levi polynomial is `U₀ - q U₁ X`. -/
@[simp]
theorem glnLeviPolynomial_one (q : A) (U : Fin 2 → A) :
    glnLeviPolynomial 1 q U = C (U 0) - C (q * U 1) * X := by
  simp [glnLeviPolynomial_def, Fin.sum_univ_two, sub_eq_add_neg]

/-- At rank two the Levi polynomial is `U₀ - q U₁ X + q³ U₂ X²`. -/
@[simp]
theorem glnLeviPolynomial_two (q : A) (U : Fin 3 → A) :
    glnLeviPolynomial 2 q U = C (U 0) - C (q * U 1) * X + C (q ^ 3 * U 2) * X ^ 2 := by
  simp [glnLeviPolynomial_def, Fin.sum_univ_three, sub_eq_add_neg, Nat.choose_two_right]

end Ring

section CommRing

variable {A : Type*} [CommRing A] {n : ℕ}

/-- **The Levi polynomial is the shifted reciprocal Hecke polynomial**:
`P(X) = (Xⁿ P^std(1/X))(q X)`, where `P^std = TauCeti.glnHeckePolynomial n q U` is the monic
Hecke polynomial. Passing from `P^std` to `P` twists by the inverse cyclotomic character. -/
theorem glnLeviPolynomial_eq_reflect_glnHeckePolynomial_comp (q : A) (U : Fin (n + 1) → A) :
    glnLeviPolynomial n q U = ((glnHeckePolynomial n q U).reflect n).comp (C q * X) := by
  ext k
  rw [comp_C_mul_X_coeff]
  rcases le_or_gt k n with hk | hk
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), (i : ℕ) = k := ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    rw [coeff_glnLeviPolynomial, coeff_reflect_glnHeckePolynomial, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add]
    ring
  · rw [coeff_glnLeviPolynomial_of_lt q U hk, coeff_reflect_glnHeckePolynomial_of_lt q U hk,
      zero_mul]

/-- **Twisting the Levi polynomial**: replacing each `Uᵢ` by `cⁱ Uᵢ` substitutes `c X` for `X`. -/
theorem glnLeviPolynomial_pow_mul (q c : A) (U : Fin (n + 1) → A) :
    (glnLeviPolynomial n q fun i ↦ c ^ (i : ℕ) * U i) =
      (glnLeviPolynomial n q U).comp (C c * X) := by
  rw [glnLeviPolynomial_eq_reflect_glnHeckePolynomial_comp,
    ← reflect_glnHeckePolynomial_comp_C_mul_X, comp_assoc,
    glnLeviPolynomial_eq_reflect_glnHeckePolynomial_comp, comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp]
  ring

/-- **Factorization of the Levi polynomial**: if the Hecke polynomial is `P^std = ∏ (X - yⱼ)`, then
`P = ∏ (1 - q yⱼ X)`. -/
theorem glnLeviPolynomial_eq_prod_of_glnHeckePolynomial_eq {q : A} {U : Fin (n + 1) → A}
    {y : Fin n → A} (h : glnHeckePolynomial n q U = ∏ j, (X - C (y j))) :
    glnLeviPolynomial n q U = ∏ j, (1 - C (q * y j) * X) := by
  have hr := reflect_prod Finset.univ (fun j ↦ X - C (y j)) (fun _ ↦ 1) fun j _ ↦
    natDegree_X_sub_C_le (y j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hr
  rw [glnLeviPolynomial_eq_reflect_glnHeckePolynomial_comp, h, hr, ← coe_compRingHom_apply,
    map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : (X - C (y j)).reflect 1 = 1 - C (y j) * X := by simp
  rw [coe_compRingHom_apply, hj, sub_comp, one_comp, mul_comp, C_comp, X_comp, C_mul]
  ring

/-- **Satake factorization of the Levi polynomial.** For `q = s²` and Satake parameters
`z₁, …, zₙ`, the substitution `Uᵢ = s^{i(n-i)} eᵢ(z)` turns the Levi polynomial into
`∏ⱼ (1 - s^{n+1} zⱼ X)`, the product of the factors `1 - q^{(n+1)/2} zⱼ X`. -/
theorem glnLeviPolynomial_pow_mul_esymm (s : A) (z : Fin n → A) :
    glnLeviPolynomial n (s ^ 2)
        (fun i ↦ s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map z).esymm i) =
      ∏ j, (1 - C (s ^ (n + 1) * z j) * X) := by
  rw [glnLeviPolynomial_eq_prod_of_glnHeckePolynomial_eq (glnHeckePolynomial_pow_mul_esymm s z)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← pow_add, show 2 + (n - 1) = n + 1 by have := j.pos; omega]

variable (n) in
/-- The **dual Levi polynomial** `P^∨(X) = c⁻¹ Xⁿ P(1/X)`, the normalized reflection of the Levi
polynomial `P = TauCeti.glnLeviPolynomial n q U` at `n`, where `c = (-1)^n q^{n(n+1)/2} Uₙ` is the
coefficient of `Xⁿ` in `P`. When `q` and `Uₙ` are units it has constant term `1`, and if
`P = ∏ (1 - q yⱼ X)` with units `yⱼ` then `P^∨ = ∏ (1 - (q yⱼ)⁻¹ X)`
(`TauCeti.glnLeviDualPolynomial_eq_prod_of_glnHeckePolynomial_eq`). It is `0` if `c` is not a
unit. -/
noncomputable def glnLeviDualPolynomial (q : A) (U : Fin (n + 1) → A) : A[X] :=
  (glnLeviPolynomial n q U).normalizedReflect n

theorem glnLeviDualPolynomial_def (q : A) (U : Fin (n + 1) → A) :
    glnLeviDualPolynomial n q U = (glnLeviPolynomial n q U).normalizedReflect n :=
  (rfl)

/-- The coefficient of `Xⁿ` in the Levi polynomial is a unit when `q` and `Uₙ` are units. -/
theorem isUnit_coeff_glnLeviPolynomial_self {q : A} {U : Fin (n + 1) → A} (hq : IsUnit q)
    (hU : IsUnit (U (Fin.last n))) : IsUnit ((glnLeviPolynomial n q U).coeff n) := by
  rw [coeff_glnLeviPolynomial_self]
  exact ((isUnit_one.neg.pow n).mul (hq.pow _)).mul hU

/-- The coefficient of `X^i` in the dual Levi polynomial is the coefficient of `X^{n-i}` in the
Levi polynomial, divided by `c = (-1)^n q^{n(n+1)/2} Uₙ`. -/
theorem coeff_glnLeviDualPolynomial (q : A) (U : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (glnLeviDualPolynomial n q U).coeff i =
      Ring.inverse ((-1) ^ n * q ^ (n + 1).choose 2 * U (Fin.last n)) *
        ((-1) ^ (n - i : ℕ) * q ^ (n - i + 1 : ℕ).choose 2 * U i.rev) := by
  have h := coeff_glnLeviPolynomial q U i.rev
  rw [Fin.val_rev, Nat.add_sub_add_right] at h
  rw [glnLeviDualPolynomial_def, coeff_normalizedReflect, coeff_glnLeviPolynomial_self,
    revAt_le i.is_le, h]

/-- The dual Levi polynomial has degree at most `n`. -/
theorem natDegree_glnLeviDualPolynomial_le (q : A) (U : Fin (n + 1) → A) :
    (glnLeviDualPolynomial n q U).natDegree ≤ n :=
  natDegree_normalizedReflect_le (natDegree_glnLeviPolynomial_le q U)

/-- The dual Levi polynomial has constant term `1` when `q` and `Uₙ` are units. -/
theorem coeff_zero_glnLeviDualPolynomial {q : A} {U : Fin (n + 1) → A} (hq : IsUnit q)
    (hU : IsUnit (U (Fin.last n))) : (glnLeviDualPolynomial n q U).coeff 0 = 1 :=
  coeff_zero_normalizedReflect (isUnit_coeff_glnLeviPolynomial_self hq hU)

/-- The coefficient of `Xⁿ` in the dual Levi polynomial is `U₀ / c`, with
`c = (-1)^n q^{n(n+1)/2} Uₙ`. -/
@[simp]
theorem coeff_glnLeviDualPolynomial_self (q : A) (U : Fin (n + 1) → A) :
    (glnLeviDualPolynomial n q U).coeff n =
      Ring.inverse ((-1) ^ n * q ^ (n + 1).choose 2 * U (Fin.last n)) * U 0 := by
  rw [glnLeviDualPolynomial_def, coeff_normalizedReflect_self, coeff_glnLeviPolynomial_self,
    coeff_zero_glnLeviPolynomial]

/-- **Duality is an involution**: for `U₀ = 1` and units `q`, `Uₙ`, the normalized reflection of
the dual Levi polynomial is the Levi polynomial. -/
theorem normalizedReflect_glnLeviDualPolynomial {q : A} {U : Fin (n + 1) → A} (hq : IsUnit q)
    (hU : IsUnit (U (Fin.last n))) (hU₀ : U 0 = 1) :
    (glnLeviDualPolynomial n q U).normalizedReflect n = glnLeviPolynomial n q U :=
  normalizedReflect_normalizedReflect_of_coeff_zero_eq_one
    (isUnit_coeff_glnLeviPolynomial_self hq hU) (by rw [coeff_zero_glnLeviPolynomial, hU₀])

/-- The dual Levi polynomial commutes with coefficient change, when `q` and `Uₙ` are units. -/
theorem map_glnLeviDualPolynomial {B : Type*} [CommRing B] (f : A →+* B) {q : A}
    {U : Fin (n + 1) → A} (hq : IsUnit q) (hU : IsUnit (U (Fin.last n))) :
    (glnLeviDualPolynomial n q U).map f = glnLeviDualPolynomial n (f q) fun i ↦ f (U i) := by
  rw [glnLeviDualPolynomial_def,
    map_normalizedReflect f (isUnit_coeff_glnLeviPolynomial_self hq hU), map_glnLeviPolynomial,
    glnLeviDualPolynomial_def]

/-- At rank zero the dual Levi polynomial is the constant `U₀ / U₀`, which is `1` when `U₀ = 1`. -/
@[simp]
theorem glnLeviDualPolynomial_zero (q : A) (U : Fin 1 → A) :
    glnLeviDualPolynomial 0 q U = C (Ring.inverse (U 0) * U 0) := by
  simp [glnLeviDualPolynomial_def, normalizedReflect_def]

/-- At rank one the dual Levi polynomial of `U₀ - q U₁ X` is `(q U₁)⁻¹ (q U₁ - U₀ X)`. For `U₀ = 1`
and a unit `q U₁` this is `1 - (q U₁)⁻¹ X`. -/
@[simp]
theorem glnLeviDualPolynomial_one (q : A) (U : Fin 2 → A) :
    glnLeviDualPolynomial 1 q U =
      C (Ring.inverse (q * U 1) * (q * U 1)) - C (Ring.inverse (q * U 1) * U 0) * X := by
  ext k
  rcases k with _ | _ | k
  · simp [glnLeviDualPolynomial_def]
  · simp [glnLeviDualPolynomial_def]
  · simp [glnLeviDualPolynomial_def, revAt_eq_self_of_lt (show 1 < k + 2 by omega), coeff_C]

/-- **Twisting the dual Levi polynomial**: for a unit `c`, replacing each `Uᵢ` by `cⁱ Uᵢ`
substitutes `c⁻¹ X` for `X` in the dual Levi polynomial. -/
theorem glnLeviDualPolynomial_pow_mul (q : A) (c : Aˣ) (U : Fin (n + 1) → A) :
    (glnLeviDualPolynomial n q fun i ↦ (c : A) ^ (i : ℕ) * U i) =
      (glnLeviDualPolynomial n q U).comp (C (↑c⁻¹ : A) * X) := by
  rw [glnLeviDualPolynomial_def, glnLeviPolynomial_pow_mul,
    normalizedReflect_comp_C_mul_X (natDegree_glnLeviPolynomial_le q U), glnLeviDualPolynomial_def]

/-- **Factorization of the dual Levi polynomial**: if `P^std = ∏ (X - yⱼ)` for units `q` and `yⱼ`,
so that `P = ∏ (1 - q yⱼ X)`, then `P^∨ = ∏ (1 - (q yⱼ)⁻¹ X)`. -/
theorem glnLeviDualPolynomial_eq_prod_of_glnHeckePolynomial_eq {q : Aˣ} {U : Fin (n + 1) → A}
    {y : Fin n → Aˣ} (h : glnHeckePolynomial n (q : A) U = ∏ j, (X - C (y j : A))) :
    glnLeviDualPolynomial n (q : A) U = ∏ j, (1 - C (↑(q * y j)⁻¹ : A) * X) := by
  have hP : glnLeviPolynomial n (q : A) U = ∏ j ∈ Finset.univ, (1 - C (↑(q * y j) : A) * X) := by
    simpa using glnLeviPolynomial_eq_prod_of_glnHeckePolynomial_eq h
  rw [glnLeviDualPolynomial_def, hP]
  simpa using normalizedReflect_prod_one_sub_C_mul_X Finset.univ fun j ↦ q * y j

/-! ### Ambient polynomials -/

variable (n) in
/-- The **symplectic ambient polynomial** `(1 - X) P(X) P^∨(X)`, of degree at most `2n + 1`,
formed from the Levi polynomial `P = TauCeti.glnLeviPolynomial n q U` and its dual; its top
coefficient is `-1` when `q` and `Uₙ` are units and `U₀ = 1`. Scholze (Lemma 5.2.5)
identifies it with the image of the Hecke polynomial of `Sp_2n` under the Satake map to its Siegel
Levi `GL n`; that identification is not part of this file. -/
noncomputable def glnSymplecticAmbientPolynomial (q : A) (U : Fin (n + 1) → A) : A[X] :=
  (1 - X) * glnLeviPolynomial n q U * glnLeviDualPolynomial n q U

theorem glnSymplecticAmbientPolynomial_def (q : A) (U : Fin (n + 1) → A) :
    glnSymplecticAmbientPolynomial n q U =
      (1 - X) * glnLeviPolynomial n q U * glnLeviDualPolynomial n q U :=
  (rfl)

variable (n) in
/-- The **unitary ambient polynomial** `P_v(X) P_{v^c}^∨(q X)`, of degree at most `2n`, formed
from the Levi polynomial of the eigenvalues `U` at a place `v` of a CM field and the dual Levi
polynomial of the eigenvalues `U'` at its complex conjugate `v^c`, with the common residue
cardinality `q`; its top coefficient is `q^n Uₙ / U'ₙ` when `q` is a unit and `U'₀ = 1`.
Scholze (Lemma 5.2.5) identifies it with the image of the Hecke polynomial of `U(n,n)` under the
Satake map to its Siegel Levi; that identification is not part of this file. -/
noncomputable def glnUnitaryAmbientPolynomial (q : A) (U U' : Fin (n + 1) → A) : A[X] :=
  glnLeviPolynomial n q U * (glnLeviDualPolynomial n q U').comp (C q * X)

theorem glnUnitaryAmbientPolynomial_def (q : A) (U U' : Fin (n + 1) → A) :
    glnUnitaryAmbientPolynomial n q U U' =
      glnLeviPolynomial n q U * (glnLeviDualPolynomial n q U').comp (C q * X) :=
  (rfl)

theorem natDegree_glnSymplecticAmbientPolynomial_le (q : A) (U : Fin (n + 1) → A) :
    (glnSymplecticAmbientPolynomial n q U).natDegree ≤ 2 * n + 1 := by
  have h1 : (1 - X : A[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (natDegree_one.trans_le zero_le_one) natDegree_X_le
  rw [glnSymplecticAmbientPolynomial_def, show 2 * n + 1 = 1 + n + n by ring]
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 (natDegree_glnLeviPolynomial_le q U))
    (natDegree_glnLeviDualPolynomial_le q U)

theorem natDegree_glnUnitaryAmbientPolynomial_le (q : A) (U U' : Fin (n + 1) → A) :
    (glnUnitaryAmbientPolynomial n q U U').natDegree ≤ 2 * n := by
  rw [glnUnitaryAmbientPolynomial_def, two_mul]
  exact natDegree_mul_le_of_le (natDegree_glnLeviPolynomial_le q U)
    ((natDegree_comp_C_mul_X_le _ _).trans (natDegree_glnLeviDualPolynomial_le q U'))

/-- The symplectic ambient polynomial has constant term `1` when `U₀ = 1` and `q`, `Uₙ` are
units. -/
theorem coeff_zero_glnSymplecticAmbientPolynomial {q : A} {U : Fin (n + 1) → A} (hq : IsUnit q)
    (hU : IsUnit (U (Fin.last n))) (hU₀ : U 0 = 1) :
    (glnSymplecticAmbientPolynomial n q U).coeff 0 = 1 := by
  simp [glnSymplecticAmbientPolynomial_def, mul_coeff_zero, hU₀,
    coeff_zero_glnLeviDualPolynomial hq hU]

/-- The unitary ambient polynomial has constant term `1` when `U₀ = 1` and `q`, `U'ₙ` are
units. -/
theorem coeff_zero_glnUnitaryAmbientPolynomial {q : A} {U U' : Fin (n + 1) → A} (hq : IsUnit q)
    (hU' : IsUnit (U' (Fin.last n))) (hU₀ : U 0 = 1) :
    (glnUnitaryAmbientPolynomial n q U U').coeff 0 = 1 := by
  rw [glnUnitaryAmbientPolynomial_def, mul_coeff_zero, comp_C_mul_X_coeff, pow_zero, mul_one,
    coeff_zero_glnLeviPolynomial, hU₀, coeff_zero_glnLeviDualPolynomial hq hU', one_mul]

/-- The symplectic ambient polynomial commutes with coefficient change, when `q` and `Uₙ` are
units. -/
theorem map_glnSymplecticAmbientPolynomial {B : Type*} [CommRing B] (f : A →+* B) {q : A}
    {U : Fin (n + 1) → A} (hq : IsUnit q) (hU : IsUnit (U (Fin.last n))) :
    (glnSymplecticAmbientPolynomial n q U).map f =
      glnSymplecticAmbientPolynomial n (f q) fun i ↦ f (U i) := by
  rw [glnSymplecticAmbientPolynomial_def, glnSymplecticAmbientPolynomial_def, Polynomial.map_mul,
    Polynomial.map_mul, map_glnLeviPolynomial, map_glnLeviDualPolynomial f hq hU,
    Polynomial.map_sub, Polynomial.map_one, map_X]

/-- The unitary ambient polynomial commutes with coefficient change, when `q` and `U'ₙ` are
units. -/
theorem map_glnUnitaryAmbientPolynomial {B : Type*} [CommRing B] (f : A →+* B) {q : A}
    {U U' : Fin (n + 1) → A} (hq : IsUnit q) (hU' : IsUnit (U' (Fin.last n))) :
    (glnUnitaryAmbientPolynomial n q U U').map f =
      glnUnitaryAmbientPolynomial n (f q) (fun i ↦ f (U i)) fun i ↦ f (U' i) := by
  rw [glnUnitaryAmbientPolynomial_def, glnUnitaryAmbientPolynomial_def, Polynomial.map_mul,
    map_glnLeviPolynomial, Polynomial.map_comp, map_glnLeviDualPolynomial f hq hU',
    Polynomial.map_mul, map_C, map_X]

/-- The top coefficient of the symplectic ambient polynomial is `-1`, when `U₀ = 1` and `q`, `Uₙ`
are units. -/
theorem coeff_glnSymplecticAmbientPolynomial_two_mul_add_one {q : A} {U : Fin (n + 1) → A}
    (hq : IsUnit q) (hU : IsUnit (U (Fin.last n))) (hU₀ : U 0 = 1) :
    (glnSymplecticAmbientPolynomial n q U).coeff (2 * n + 1) = -1 := by
  have h1 : (1 - X : A[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (natDegree_one.trans_le zero_le_one) natDegree_X_le
  have hc := isUnit_coeff_glnLeviPolynomial_self hq hU
  rw [glnSymplecticAmbientPolynomial_def, show 2 * n + 1 = 1 + n + n by ring,
    coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le_of_le h1 (natDegree_glnLeviPolynomial_le q U))
      (natDegree_glnLeviDualPolynomial_le q U),
    coeff_mul_add_eq_of_natDegree_le h1 (natDegree_glnLeviPolynomial_le q U),
    glnLeviDualPolynomial_def, coeff_normalizedReflect_self, coeff_zero_glnLeviPolynomial, hU₀]
  have hX : (1 - X : A[X]).coeff 1 = -1 := by simp [coeff_one]
  rw [hX]
  linear_combination -Ring.mul_inverse_cancel _ hc

/-- **The top coefficient of the unitary ambient polynomial** is `q^n Uₙ / U'ₙ`, when `U'₀ = 1`
and `q` is a unit: the signs `(-1)^n` of the top coefficients of the two Levi polynomials cancel.
If `U'ₙ` is not a unit, both sides vanish. The sign is `(-1)^{2n} = 1`, which corrects the sign
of the top coefficient in Scholze, Lemma 5.2.5(ii)–(iii), pp. 1042–1043. -/
theorem coeff_glnUnitaryAmbientPolynomial_two_mul {q : A} {U U' : Fin (n + 1) → A}
    (hq : IsUnit q) (hU'₀ : U' 0 = 1) :
    (glnUnitaryAmbientPolynomial n q U U').coeff (2 * n) =
      q ^ n * U (Fin.last n) * Ring.inverse (U' (Fin.last n)) := by
  have hs : IsUnit ((-1 : A) ^ n * q ^ (n + 1).choose 2) := (isUnit_one.neg.pow n).mul (hq.pow _)
  rw [glnUnitaryAmbientPolynomial_def, two_mul,
    coeff_mul_add_eq_of_natDegree_le (natDegree_glnLeviPolynomial_le q U)
      ((natDegree_comp_C_mul_X_le _ _).trans (natDegree_glnLeviDualPolynomial_le q U')),
    comp_C_mul_X_coeff, coeff_glnLeviDualPolynomial_self, coeff_glnLeviPolynomial_self, hU'₀,
    mul_one, Ring.mul_inverse_rev]
  linear_combination (q ^ n * U (Fin.last n) * Ring.inverse (U' (Fin.last n))) *
    Ring.mul_inverse_cancel _ hs

/-- **The twisted symplectic ambient polynomial is a twisted product**: twisting the eigenvalues
`Uᵢ ↦ u⁻ⁱ Uᵢ` turns the ambient polynomial into `(1 - X) P(u⁻¹ X) P^∨(u X)`. -/
theorem glnSymplecticAmbientPolynomial_inv_pow_mul (q : A) (u : Aˣ) (U : Fin (n + 1) → A) :
    (glnSymplecticAmbientPolynomial n q fun i ↦ (↑u⁻¹ : A) ^ (i : ℕ) * U i) =
      (1 - X) * (glnLeviPolynomial n q U).weightedProduct (glnLeviDualPolynomial n q U) u := by
  rw [glnSymplecticAmbientPolynomial_def, glnLeviPolynomial_pow_mul, glnLeviDualPolynomial_pow_mul,
    inv_inv, weightedProduct_def, mul_assoc]

/-- **The twisted unitary ambient polynomial is a twisted product**: twisting the eigenvalues at `v`
and at `v^c` by the same `Uᵢ ↦ u⁻ⁱ Uᵢ` turns the ambient polynomial into
`P_v(u⁻¹ X) P_{v^c}^∨(u q X)`. -/
theorem glnUnitaryAmbientPolynomial_inv_pow_mul (q : A) (u : Aˣ) (U U' : Fin (n + 1) → A) :
    (glnUnitaryAmbientPolynomial n q (fun i ↦ (↑u⁻¹ : A) ^ (i : ℕ) * U i)
        fun i ↦ (↑u⁻¹ : A) ^ (i : ℕ) * U' i) =
      (glnLeviPolynomial n q U).weightedProduct
        ((glnLeviDualPolynomial n q U').comp (C q * X)) u := by
  rw [glnUnitaryAmbientPolynomial_def, glnLeviPolynomial_pow_mul, glnLeviDualPolynomial_pow_mul,
    inv_inv, weightedProduct_def, comp_assoc, comp_assoc]
  congr 2
  simp only [mul_comp, C_comp, X_comp]
  ring

end CommRing

end TauCeti
