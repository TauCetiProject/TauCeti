/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Weil lift of a polynomial

For a polynomial `h = ∑ a_i T^i` and a natural number `g ≥ deg h`, the Weil lift
`weilLift q g h = ∑_{i ≤ g} a_i (X ^ 2 + q) ^ i X ^ (g - i)` is the polynomial
`P(T) = T ^ g * h(T + q / T)` with the powers of `T` cleared. It reverses the passage from a
symmetric polynomial `P` to its real Weil polynomial `TauCeti.realWeilPolynomial`
(`TauCeti.realWeilPolynomial_spec`).

## Main definitions

* `TauCeti.weilLift q g h`: the polynomial `∑_{i ≤ g} a_i (X ^ 2 + q) ^ i X ^ (g - i)`.

## Main statements

* `TauCeti.aeval_weilLift`: if `deg h ≤ g` and `x * y = q`, then the value of the Weil lift at `x`
  is `x ^ g * h(x + y)`.
* `TauCeti.monic_weilLift`: if the coefficient of `X ^ g` in `h` is `1`, the Weil lift is monic.
* `TauCeti.coeff_zero_weilLift`: the constant term of the Weil lift is `q ^ g` times the
  coefficient of `X ^ g` in `h`.
* `TauCeti.map_weilLift`: the Weil lift commutes with ring homomorphisms.
* `TauCeti.weilLift_mul`: the Weil lift is multiplicative, the genera adding up.
* `TauCeti.weilLift_multiset_prod_X_sub_C`: the Weil lift of `∏ (X - xᵢ)` is `∏ (X ^ 2 - xᵢ X + q)`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial Finset

variable {R : Type*} [CommSemiring R]

/-- The **Weil lift** `∑_{i ≤ g} a_i (X ^ 2 + q) ^ i X ^ (g - i)` of a polynomial
`h = ∑ a_i T^i`. For `deg h ≤ g` it is `T ^ g * h(T + q / T)` with the powers of `T` cleared
(`aeval_weilLift`). -/
noncomputable def weilLift (q : R) (g : ℕ) (h : R[X]) : R[X] :=
  ∑ i ∈ range (g + 1), C (h.coeff i) * (X ^ 2 + C q) ^ i * X ^ (g - i)

/-- The defining formula of `weilLift`. -/
theorem weilLift_def (q : R) (g : ℕ) (h : R[X]) :
    weilLift q g h = ∑ i ∈ range (g + 1), C (h.coeff i) * (X ^ 2 + C q) ^ i * X ^ (g - i) := by
  rw [weilLift]

/-- **The Weil lift at `x` is `x ^ g * h(x + y)` when `x * y = q`**, for `deg h ≤ g`, in any
commutative `R`-algebra. -/
theorem aeval_weilLift {A : Type*} [CommSemiring A] [Algebra R A] {q : R} {g : ℕ} {h : R[X]}
    (hg : h.natDegree ≤ g) {x y : A} (hxy : x * y = algebraMap R A q) :
    aeval x (weilLift q g h) = x ^ g * aeval (x + y) h := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hg), mul_sum, weilLift_def, map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, Algebra.smul_def]
  rw [← hxy, pow_two x, ← mul_add, mul_pow, ← pow_sub_mul_pow x hi]
  ring

/-- **The constant term of the Weil lift** is `q ^ g` times the coefficient of `X ^ g` in `h`. -/
@[simp]
theorem coeff_zero_weilLift (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).coeff 0 = q ^ g * h.coeff g := by
  rw [coeff_zero_eq_eval_zero, weilLift_def, eval_finsetSum, sum_range_succ,
    sum_eq_zero fun i hi ↦ ?_]
  · simp [mul_comm]
  · have hgi : g - i ≠ 0 := by
      have := mem_range.1 hi
      omega
    simp [hgi]

/-- **The Weil lift is monic** when the coefficient of `X ^ g` in `h` is `1`, for instance when
`h` is monic of degree `g`. -/
theorem monic_weilLift {q : R} {g : ℕ} {h : R[X]} (hh : h.coeff g = 1) :
    (weilLift q g h).Monic := by
  nontriviality R
  have hA : (X ^ 2 + C q).Monic := monic_X_pow_add_C q two_ne_zero
  have hdeg : ((X ^ 2 + C q) ^ g).degree = ((2 * g : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (hA.pow g).ne_zero, hA.natDegree_pow, natDegree_X_pow_add_C,
      mul_comm]
  have hlast : C (h.coeff g) * (X ^ 2 + C q) ^ g * X ^ (g - g) = (X ^ 2 + C q) ^ g := by
    simp [hh]
  rw [weilLift_def, sum_range_succ, hlast]
  refine (hA.pow g).add_of_right <| (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff (by rw [hdeg]; exact WithBot.bot_lt_coe _)).2 fun i hi ↦ ?_
  have hi : i < g := mem_range.1 hi
  -- the term of index `i < g` has degree at most `2 i + (g - i) < 2 g`
  have hle : (C (h.coeff i) * (X ^ 2 + C q) ^ i * X ^ (g - i)).natDegree ≤ i * 2 + (g - i) :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le_of_le i natDegree_X_pow_add_C.le)) (natDegree_X_pow_le _)
  have hlt : (C (h.coeff i) * (X ^ 2 + C q) ^ i * X ^ (g - i)).natDegree < 2 * g :=
    hle.trans_lt (by omega)
  rw [hdeg]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hlt)

/-- The Weil lift commutes with ring homomorphisms. -/
@[simp]
theorem map_weilLift {S : Type*} [CommSemiring S] (f : R →+* S) (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).map f = weilLift (f q) g (h.map f) := by
  simp [weilLift_def, Polynomial.map_sum]

/-- The Weil lift of the constant polynomial `1` in genus `0` is `1`. -/
@[simp]
theorem weilLift_zero_one (q : R) : weilLift q 0 1 = 1 := by
  simp [weilLift_def]

/-- **The Weil lift is multiplicative**: for `deg h₁ ≤ g₁` and `deg h₂ ≤ g₂`, the Weil lift of
`h₁ * h₂` in genus `g₁ + g₂` is the product of the Weil lifts of `h₁` and `h₂`. -/
theorem weilLift_mul {q : R} {g₁ g₂ : ℕ} {h₁ h₂ : R[X]} (hg₁ : h₁.natDegree ≤ g₁)
    (hg₂ : h₂.natDegree ≤ g₂) :
    weilLift q (g₁ + g₂) (h₁ * h₂) = weilLift q g₁ h₁ * weilLift q g₂ h₂ := by
  -- compare the values at the invertible element `T` of the Laurent polynomials
  have hT : LaurentPolynomial.T 1 * (LaurentPolynomial.C q * LaurentPolynomial.T (-1)) =
      algebraMap R (LaurentPolynomial R) q := by
    rw [mul_left_comm, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.algebraMap_apply]
  have hval (p : R[X]) : aeval (LaurentPolynomial.T 1 : LaurentPolynomial R) p = toLaurent p := by
    rw [← toLaurent_X, ← toLaurentAlg_apply, aeval_algHom_apply, aeval_X_left_apply,
      toLaurentAlg_apply]
  apply toLaurent_injective
  rw [map_mul, ← hval, ← hval, ← hval, aeval_weilLift (natDegree_mul_le_of_le hg₁ hg₂) hT,
    aeval_weilLift hg₁ hT, aeval_weilLift hg₂ hT, map_mul, pow_add, mul_mul_mul_comm]

section CommRing

variable {A : Type*} [CommRing A]

/-- The Weil lift of `X - x` in genus `1` is `X ^ 2 - x X + q`. -/
theorem weilLift_one_X_sub_C (q x : A) : weilLift q 1 (X - C x) = X ^ 2 - C x * X + C q := by
  simp [weilLift_def, sum_range_succ, coeff_X, coeff_C]
  ring

/-- **The Weil lift of a split monic polynomial**: the Weil lift of `∏ (X - x)`, over a multiset of
elements `x`, is `∏ (X ^ 2 - x X + q)`. -/
theorem weilLift_multiset_prod_X_sub_C (q : A) (s : Multiset A) :
    weilLift q s.card (s.map fun x ↦ X - C x).prod =
      (s.map fun x ↦ X ^ 2 - C x * X + C q).prod := by
  nontriviality A
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, add_comm, weilLift_mul (natDegree_X_sub_C_le x)
        (natDegree_multiset_prod_X_sub_C_eq_card s).le, ih, weilLift_one_X_sub_C]

end CommRing

end TauCeti
