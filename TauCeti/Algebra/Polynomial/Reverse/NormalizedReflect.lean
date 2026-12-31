/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Normalized reflections

For a polynomial `P` of degree at most `N` with constant term `1` and unit coefficient `c` of `X^N`,
the *normalized reflection* `c⁻¹ Xᴺ P(1/X)` again has constant term `1` and degree at most `N`.
If `P = ∏ (1 - αᵢ X)` with units `αᵢ`, it is `∏ (1 - αᵢ⁻¹ X)`. This is the form in which the
characteristic polynomial `det(1 - X g)` of a representation becomes that of its dual, and it is
how the polynomial of the dual of a Levi factor is formed from that of the Levi factor in the
boundary computations of Scholze's paper on torsion.

Here it is defined over any commutative semiring as `C (Ring.inverse (P.coeff N)) * P.reflect N`.
Taking the inverse of the coefficient of `P` itself, rather than of an extra unit argument, makes
the normalized reflection a function of `P` and `N` alone; it is `0` if `P.coeff N` is not a unit.

## Main definitions

* `Polynomial.normalizedReflect N P`: the reflection of `P` at `N`, divided by `P.coeff N`.

## Main results

* `Polynomial.coeff_zero_normalizedReflect`: the constant coefficient is `1` when `P.coeff N` is a
  unit.
* `Polynomial.normalizedReflect_normalizedReflect`: if the coefficient of `X^N` in `P` is a unit,
  reflecting twice divides `P` by its constant term.
* `Polynomial.normalizedReflect_normalizedReflect_of_coeff_zero_eq_one`: normalized reflection is
  an involution on polynomials with constant term `1` and unit coefficient of `X^N`.
* `Polynomial.map_normalizedReflect`: compatibility with coefficient change.
* `Polynomial.normalizedReflect_mul`, `Polynomial.normalizedReflect_prod`: compatibility with
  products, at the sum of the degree bounds.
* `Polynomial.normalizedReflect_comp_C_mul_X`: substituting `u X` for `X` before the reflection
  amounts to substituting `u⁻¹ X` after it.
* `Polynomial.normalizedReflect_prod_one_sub_C_mul_X`: the roots are inverted,
  `∏ (1 - αᵢ X) ↦ ∏ (1 - αᵢ⁻¹ X)`.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), the polynomials defined after Lemma 5.2.5.
-/

public section

namespace Polynomial

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {N : ℕ} {p q : R[X]}

/-- The **normalized reflection** of `p` at `N`: the reflection `Xᴺ p(1/X)` divided by the
coefficient `c` of `X^N` in `p`, which is its constant coefficient. If `p` has constant term `1`
and `c` is a unit, then it has constant term `1` and its coefficient of `X^N` is `c⁻¹`; if
`p = ∏ (1 - αᵢ X)` with units `αᵢ`, it is `∏ (1 - αᵢ⁻¹ X)`. It is `0` if `c` is not a unit. -/
noncomputable def normalizedReflect (N : ℕ) (p : R[X]) : R[X] :=
  C (Ring.inverse (p.coeff N)) * p.reflect N

theorem normalizedReflect_def (N : ℕ) (p : R[X]) :
    p.normalizedReflect N = C (Ring.inverse (p.coeff N)) * p.reflect N :=
  (rfl)

/-- The coefficient of `X^i` in the normalized reflection is that of `X^(N - i)` in `p` for `i ≤ N`,
and that of `X^i` for `i > N` (which vanishes when `p.natDegree ≤ N`), divided by the coefficient
of `X^N`. -/
@[simp, grind =]
theorem coeff_normalizedReflect (N : ℕ) (p : R[X]) (i : ℕ) :
    (p.normalizedReflect N).coeff i = Ring.inverse (p.coeff N) * p.coeff (revAt N i) := by
  rw [normalizedReflect_def, coeff_C_mul, coeff_reflect]

/-- The normalized reflection has constant term `1` when the coefficient of `X^N` is a unit. -/
theorem coeff_zero_normalizedReflect (h : IsUnit (p.coeff N)) :
    (p.normalizedReflect N).coeff 0 = 1 := by
  rw [coeff_normalizedReflect, revAt_zero, Ring.inverse_mul_cancel _ h]

/-- The coefficient of `X^N` in the normalized reflection is `p(0) / p.coeff N`. -/
theorem coeff_normalizedReflect_self (N : ℕ) (p : R[X]) :
    (p.normalizedReflect N).coeff N = Ring.inverse (p.coeff N) * p.coeff 0 := by
  rw [coeff_normalizedReflect, revAt_le le_rfl, Nat.sub_self]

/-- The normalized reflection vanishes if the coefficient of `X^N` is not a unit. -/
theorem normalizedReflect_of_not_isUnit (h : ¬IsUnit (p.coeff N)) : p.normalizedReflect N = 0 := by
  rw [normalizedReflect_def, Ring.inverse_non_unit _ h, C_0, zero_mul]

/-- The normalized reflection at a bound on the degree stays within that bound. -/
theorem natDegree_normalizedReflect_le (hp : p.natDegree ≤ N) :
    (p.normalizedReflect N).natDegree ≤ N :=
  (natDegree_C_mul_le _ _).trans (natDegree_reflect_le_of_natDegree_le hp)

/-- Normalizing twice divides `p` by its constant term. -/
theorem normalizedReflect_normalizedReflect (h : IsUnit (p.coeff N)) :
    (p.normalizedReflect N).normalizedReflect N = C (Ring.inverse (p.coeff 0)) * p := by
  rw [normalizedReflect_def (p := p.normalizedReflect N), coeff_normalizedReflect_self,
    normalizedReflect_def, reflect_C_mul, reflect_reflect, ← mul_assoc, ← C_mul]
  simp [Ring.mul_inverse_rev, Ring.inverse_inverse h, mul_assoc, Ring.mul_inverse_cancel _ h]

/-- **Normalized reflection is an involution** on polynomials with constant term `1` whose
coefficient of `X^N` is a unit. -/
theorem normalizedReflect_normalizedReflect_of_coeff_zero_eq_one (h : IsUnit (p.coeff N))
    (h0 : p.coeff 0 = 1) : (p.normalizedReflect N).normalizedReflect N = p := by
  rw [normalizedReflect_normalizedReflect h, h0, Ring.inverse_one, C_1, one_mul]

/-- Normalized reflection commutes with coefficient change along a ring map, when the coefficient
of `X^N` is a unit. -/
theorem map_normalizedReflect (f : R →+* S) (h : IsUnit (p.coeff N)) :
    (p.normalizedReflect N).map f = (p.map f).normalizedReflect N := by
  rw [normalizedReflect_def, normalizedReflect_def, Polynomial.map_mul, map_C, reflect_map,
    coeff_map, h.map_ringInverse f]

/-- **Normalized reflection is multiplicative**: at the sum of degree bounds of the factors, the
normalized reflection of a product is the product of the normalized reflections. -/
theorem normalizedReflect_mul {M : ℕ} (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ N) :
    (p * q).normalizedReflect (M + N) = p.normalizedReflect M * q.normalizedReflect N := by
  rw [normalizedReflect_def, normalizedReflect_def, normalizedReflect_def,
    coeff_mul_add_eq_of_natDegree_le hp hq, reflect_mul p q hp hq, Ring.mul_inverse_rev, C_mul]
  ring

/-- Normalized reflection of a finite product, at the sum of degree bounds of its factors. -/
theorem normalizedReflect_prod {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).normalizedReflect (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).normalizedReflect (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalizedReflect_def]
  | insert a s ha ih =>
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (natDegree_prod_le _ _).trans <|
        Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      normalizedReflect_mul (h a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- **Twisting the normalized reflection.** Substituting `u X` for `X` in `p` and then reflecting
gives the normalized reflection of `p` with `u⁻¹ X` substituted for `X`. -/
theorem normalizedReflect_comp_C_mul_X (hp : p.natDegree ≤ N) (u : Rˣ) :
    (p.comp (C (u : R) * X)).normalizedReflect N =
      (p.normalizedReflect N).comp (C (↑u⁻¹ : R) * X) := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_normalizedReflect, coeff_normalizedReflect, comp_C_mul_X_coeff,
    comp_C_mul_X_coeff, Ring.mul_inverse_rev]
  rcases le_or_gt i N with hi | hi
  · have hu : Ring.inverse ((u : R) ^ N) * (u : R) ^ (N - i) = (↑u⁻¹ : R) ^ i := by
      rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ (u.isUnit.pow N), ← pow_sub_mul_pow (u : R) hi,
        mul_assoc, ← mul_pow]
      simp
    rw [revAt_le hi, ← hu]
    ring
  · rw [revAt_eq_self_of_lt hi, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
    simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The normalized reflection of `1 - a X` at `1`, for a unit `a`, is `1 - a⁻¹ X`. -/
theorem normalizedReflect_one_sub_C_mul_X (a : Rˣ) :
    (1 - C (a : R) * X).normalizedReflect 1 = 1 - C (↑a⁻¹ : R) * X := by
  have hc : (1 - C (a : R) * X).coeff 1 = ((-a : Rˣ) : R) := by
    rw [coeff_sub, coeff_one, coeff_C_mul_X]
    simp
  have hr : (1 - C (a : R) * X).reflect 1 = X - C (a : R) := by simp
  have ha : C (↑a⁻¹ : R) * C (a : R) = 1 := by simp [← C_mul]
  rw [normalizedReflect_def, hc, Ring.inverse_unit, hr]
  simp only [inv_neg, Units.val_neg, map_neg]
  linear_combination ha

/-- **The normalized reflection inverts the roots**: for units `αᵢ`, the normalized reflection of
`∏ (1 - αᵢ X)` at the number of factors is `∏ (1 - αᵢ⁻¹ X)`. -/
theorem normalizedReflect_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) (α : ι → Rˣ) :
    (∏ i ∈ s, (1 - C (α i : R) * X)).normalizedReflect s.card =
      ∏ i ∈ s, (1 - C (↑(α i)⁻¹ : R) * X) := by
  have h := normalizedReflect_prod s (fun i ↦ 1 - C (α i : R) * X) (fun _ ↦ 1) fun i _ ↦
    natDegree_sub_le_of_le (natDegree_one.trans_le zero_le_one)
      ((natDegree_C_mul_le _ X).trans natDegree_X_le)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ ↦ normalizedReflect_one_sub_C_mul_X (α i)

end CommRing

end Polynomial
