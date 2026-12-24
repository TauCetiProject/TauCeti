/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators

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
  is `x ^ g * h(x + y)`; `TauCeti.eval_weilLift` is the form for `x`, `y` in the coefficient ring.
* `TauCeti.weilLift_C`, `TauCeti.weilLift_one`, `TauCeti.weilLift_add`, `TauCeti.weilLift_C_mul`,
  `TauCeti.weilLift_sum`: the Weil lift of a constant `a` is `a X ^ g`, and the Weil lift is linear.
* `TauCeti.monic_weilLift`: if the coefficient of `X ^ g` in `h` is `1`, the Weil lift is monic.
* `TauCeti.coeff_weilLift_add_natDegree`: if `deg h ≤ g`, the coefficient of `X ^ (g + deg h)`
  in the Weil lift is the leading coefficient of `h`.
* `TauCeti.weilLift_zero_left`: for `q = 0` and `deg h ≤ g`, the Weil lift is `X ^ g * h`.
* `TauCeti.coeff_zero_weilLift`: the constant term of the Weil lift is `q ^ g` times the
  coefficient of `X ^ g` in `h`.
* `TauCeti.weilLift_mul`: if `deg h₁ ≤ g₁` and `deg h₂ ≤ g₂`, the Weil lift of `h₁ * h₂` in
  degree `g₁ + g₂` is the product of the Weil lifts.
* `TauCeti.weilLift_multiset_prod_X_sub_C`: over a commutative ring, the Weil lift of
  `∏ (X - u)` in degree `card s`, the number of factors, is `∏ (X ^ 2 - u X + q)`.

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

/-- The Weil lift of the zero polynomial is zero. -/
@[simp]
theorem weilLift_zero (q : R) (g : ℕ) : weilLift q g 0 = 0 := by
  simp [weilLift_def]

/-- For `q = 0` and `deg h ≤ g`, the Weil lift is `X ^ g * h`. -/
theorem weilLift_zero_left {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) :
    weilLift 0 g h = X ^ g * h := by
  rw [weilLift_def]
  conv_rhs => rw [h.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hg), mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [map_zero, add_zero, ← pow_mul, mul_assoc, ← pow_add, show 2 * i + (g - i) = g + i by omega,
    pow_add]
  ring

/-- The Weil lift is additive. -/
@[simp]
theorem weilLift_add (q : R) (g : ℕ) (h₁ h₂ : R[X]) :
    weilLift q g (h₁ + h₂) = weilLift q g h₁ + weilLift q g h₂ := by
  simp only [weilLift_def, coeff_add, map_add, add_mul, sum_add_distrib]

/-- A constant factor of `h` is a constant factor of its Weil lift. -/
@[simp]
theorem weilLift_C_mul (q : R) (g : ℕ) (c : R) (h : R[X]) :
    weilLift q g (C c * h) = C c * weilLift q g h := by
  simp only [weilLift_def, coeff_C_mul, map_mul, mul_sum, mul_assoc]

/-- The Weil lift of a finite sum is the sum of the Weil lifts. -/
@[simp]
theorem weilLift_sum {ι : Type*} (q : R) (g : ℕ) (s : Finset ι) (h : ι → R[X]) :
    weilLift q g (∑ j ∈ s, h j) = ∑ j ∈ s, weilLift q g (h j) := by
  simp only [weilLift_def, finsetSum_coeff, map_sum, sum_mul]
  exact sum_comm

/-- The Weil lift of a monomial `a T ^ i` with `i ≤ g` is `a (X ^ 2 + q) ^ i X ^ (g - i)`. -/
theorem weilLift_monomial (q : R) {g i : ℕ} (hi : i ≤ g) (a : R) :
    weilLift q g (monomial i a) = C a * (X ^ 2 + C q) ^ i * X ^ (g - i) := by
  rw [weilLift_def, sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi))]
  · rw [coeff_monomial_same]
  · intro j _ hj
    rw [coeff_monomial_of_ne a hj, map_zero, zero_mul, zero_mul]

/-- The Weil lift of a constant `a` is `a X ^ g`. -/
@[simp]
theorem weilLift_C (q : R) (g : ℕ) (a : R) : weilLift q g (C a) = C a * X ^ g := by
  simpa using weilLift_monomial q (Nat.zero_le g) a

/-- The Weil lift of `1` is `X ^ g`. -/
@[simp]
theorem weilLift_one (q : R) (g : ℕ) : weilLift q g 1 = X ^ g := by
  rw [← C_1, weilLift_C, C_1, one_mul]

/-- **The Weil lift is multiplicative** in the polynomial and the degree: for `deg h₁ ≤ g₁` and
`deg h₂ ≤ g₂`, the Weil lift of `h₁ * h₂` in degree `g₁ + g₂` is the product of the two lifts. -/
theorem weilLift_mul (q : R) {g₁ g₂ : ℕ} {h₁ h₂ : R[X]} (hg₁ : h₁.natDegree ≤ g₁)
    (hg₂ : h₂.natDegree ≤ g₂) :
    weilLift q (g₁ + g₂) (h₁ * h₂) = weilLift q g₁ h₁ * weilLift q g₂ h₂ := by
  rw [h₁.as_sum_range' _ (Nat.lt_succ_of_le hg₁), h₂.as_sum_range' _ (Nat.lt_succ_of_le hg₂)]
  simp only [sum_mul_sum, weilLift_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hi : i ≤ g₁ := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hj : j ≤ g₂ := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [monomial_mul_monomial, weilLift_monomial q (Nat.add_le_add hi hj),
    weilLift_monomial q hi, weilLift_monomial q hj, ← tsub_add_tsub_comm hi hj, map_mul,
    pow_add, pow_add]
  ring

/-- The Weil lift commutes with a ring homomorphism applied to `q` and to the coefficients. -/
theorem map_weilLift {S : Type*} [CommSemiring S] (f : R →+* S) (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).map f = weilLift (f q) g (h.map f) := by
  simp [weilLift_def, Polynomial.map_sum]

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

/-- The form of `aeval_weilLift` in the coefficient ring: for `deg h ≤ g` and `x * y = q`, the Weil
lift takes the value `x ^ g * h(x + y)` at `x`.
The hypothesis `x * y = q` is needed: for `g = q = 1`, `h = X` and `x = y = 0`, the lift
`X ^ 2 + 1` takes the value `1` at `x`. -/
theorem eval_weilLift {q : R} {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) {x y : R}
    (hxy : x * y = q) : (weilLift q g h).eval x = x ^ g * h.eval (x + y) := by
  rw [← coe_aeval_eq_eval x, ← coe_aeval_eq_eval (x + y)]
  exact aeval_weilLift hg (by rw [hxy, Algebra.algebraMap_self, RingHom.id_apply])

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

/-- For `deg h ≤ g`, the coefficient of `X ^ (g + deg h)` in the Weil lift is the leading
coefficient of `h`. -/
theorem coeff_weilLift_add_natDegree (q : R) {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) :
    (weilLift q g h).coeff (g + h.natDegree) = h.leadingCoeff := by
  nontriviality R
  have hA : (X ^ 2 + C q).Monic := monic_X_pow_add_C q two_ne_zero
  have hdeg (i : ℕ) : ((X ^ 2 + C q) ^ i).natDegree = i * 2 := by
    rw [hA.natDegree_pow, natDegree_X_pow_add_C]
  rw [weilLift_def, finsetSum_coeff,
    sum_eq_single_of_mem h.natDegree (mem_range.2 (Nat.lt_succ_of_le hg))]
  · have htop : ((X ^ 2 + C q) ^ h.natDegree).coeff (h.natDegree * 2) = 1 := by
      rw [← hdeg, (hA.pow _).coeff_natDegree]
    rw [show g + h.natDegree = h.natDegree * 2 + (g - h.natDegree) by omega, coeff_mul_X_pow,
      coeff_C_mul, htop, mul_one, coeff_natDegree]
  intro i _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine coeff_eq_zero_of_natDegree_lt <| (natDegree_mul_le_of_le
      ((natDegree_C_mul_le _ _).trans (hdeg i).le) (natDegree_X_pow_le _)).trans_lt ?_
    omega
  · simp [coeff_eq_zero_of_natDegree_lt hlt]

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

section CommRing

variable {R : Type*} [CommRing R]

/-- The Weil lift of the linear factor `X - u` in degree `1` is `X ^ 2 - u X + q`. -/
theorem weilLift_X_sub_C (q u : R) : weilLift q 1 (X - C u) = X ^ 2 - C u * X + C q := by
  simp [weilLift_def, sum_range_succ, coeff_X, coeff_C]
  ring

/-- **The Weil lift of a product of linear factors** `∏ (X - u)`, in the degree given by the number
of factors, is the product `∏ (X ^ 2 - u X + q)`. -/
theorem weilLift_multiset_prod_X_sub_C (q : R) (s : Multiset R) :
    weilLift q s.card (s.map fun u ↦ X - C u).prod =
      (s.map fun u ↦ X ^ 2 - C u * X + C q).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u s ih =>
    have hs : (s.map fun u ↦ X - C u).prod.natDegree ≤ s.card := by
      nontriviality R
      exact (natDegree_multiset_prod_X_sub_C_eq_card s).le
    rw [Multiset.card_cons, add_comm, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, weilLift_mul q (natDegree_X_sub_C_le u) hs, weilLift_X_sub_C, ih]

end CommRing

end TauCeti
