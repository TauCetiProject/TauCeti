/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Homogenize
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

* `TauCeti.weilLift_eq_aeval_homogenize`: the Weil lift is `h.homogenize g` evaluated at
  `(X ^ 2 + q, X)`.
* `TauCeti.aeval_weilLift`: if `deg h ≤ g` and `x * y = q`, then the value of the Weil lift at `x`
  is `x ^ g * h(x + y)`; `TauCeti.eval_weilLift` is the form for `x`, `y` in the coefficient ring.
* `TauCeti.weilLift_C`, `TauCeti.weilLift_one`, `TauCeti.weilLift_add`, `TauCeti.weilLift_C_mul`,
  `TauCeti.weilLift_sum`: the Weil lift of a constant `a` is `a X ^ g`, and the Weil lift is linear.
* `TauCeti.monic_weilLift`: if the coefficient of `X ^ g` in `h` is `1`, the Weil lift is monic.
* `TauCeti.coeff_weilLift_add_natDegree`: if `deg h ≤ g`, the coefficient of `X ^ (g + deg h)`
  in the Weil lift is the leading coefficient of `h`.
* `TauCeti.natDegree_weilLift`: for `h ≠ 0` with `deg h ≤ g`, the Weil lift has degree
  `g + deg h`.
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

/-- **The Weil lift is the homogenization** of `h` in degree `g`, evaluated at `(X ^ 2 + q, X)`. -/
theorem weilLift_eq_aeval_homogenize (q : R) (g : ℕ) (h : R[X]) :
    weilLift q g h = MvPolynomial.aeval ![X ^ 2 + C q, X] (h.homogenize g) := by
  rw [weilLift_def, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    Fin.prod_univ_two]
  simp [Polynomial.algebraMap_eq, mul_assoc]

/-- The Weil lift of the zero polynomial is zero. -/
@[simp]
theorem weilLift_zero (q : R) (g : ℕ) : weilLift q g 0 = 0 := by
  simp [weilLift_eq_aeval_homogenize]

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
  simp only [weilLift_eq_aeval_homogenize, homogenize_add, map_add]

/-- A constant factor of `h` is a constant factor of its Weil lift. -/
@[simp]
theorem weilLift_C_mul (q : R) (g : ℕ) (c : R) (h : R[X]) :
    weilLift q g (C c * h) = C c * weilLift q g h := by
  simp only [weilLift_eq_aeval_homogenize, homogenize_C_mul, map_mul, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

/-- The Weil lift of a finite sum is the sum of the Weil lifts. -/
@[simp]
theorem weilLift_sum {ι : Type*} (q : R) (g : ℕ) (s : Finset ι) (h : ι → R[X]) :
    weilLift q g (∑ j ∈ s, h j) = ∑ j ∈ s, weilLift q g (h j) := by
  simp only [weilLift_eq_aeval_homogenize, homogenize_finsetSum, map_sum]

/-- The Weil lift of a monomial `a T ^ i` with `i ≤ g` is `a (X ^ 2 + q) ^ i X ^ (g - i)`. -/
theorem weilLift_monomial (q : R) {g i : ℕ} (hi : i ≤ g) (a : R) :
    weilLift q g (monomial i a) = C a * (X ^ 2 + C q) ^ i * X ^ (g - i) := by
  rw [← C_mul_X_pow_eq_monomial, weilLift_C_mul, weilLift_eq_aeval_homogenize,
    homogenize_X_pow hi]
  simp [mul_assoc]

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
  simp only [weilLift_eq_aeval_homogenize, homogenize_mul h₁ h₂ hg₁ hg₂, map_mul]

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

/-- The Weil lift in degree `g` has degree at most `2 g`. -/
theorem natDegree_weilLift_le_two_mul (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).natDegree ≤ 2 * g := by
  rw [weilLift_def]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi : i ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hi)
  refine (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
    (natDegree_pow_le_of_le i (natDegree_add_C.le.trans (natDegree_X_pow_le 2))))
    (natDegree_X_pow_le _)).trans (by omega)

/-- The coefficient of `X ^ (2 g)` in the Weil lift is the coefficient of `X ^ g` in `h`. -/
@[simp]
theorem coeff_two_mul_weilLift (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).coeff (2 * g) = h.coeff g := by
  have hA : (X ^ 2 + C q).natDegree ≤ 2 := natDegree_add_C.le.trans (natDegree_X_pow_le 2)
  rw [weilLift_def, finsetSum_coeff, sum_eq_single_of_mem g (self_mem_range_succ g)]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, mul_comm 2 g,
      coeff_pow_of_natDegree_le hA, coeff_add, coeff_X_pow_self, coeff_C, ite_eq_right two_ne_zero,
      add_zero, one_pow, mul_one]
  intro i hi hne
  have hi : i < g := lt_of_le_of_ne (Nat.lt_succ_iff.1 (mem_range.1 hi)) hne
  refine coeff_eq_zero_of_natDegree_lt <| (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
    (natDegree_pow_le_of_le i hA)) (natDegree_X_pow_le _)).trans_lt (by omega)

/-- For `deg h ≤ g`, the Weil lift in degree `g` is the one in degree `deg h` times a power of
`X`. -/
private theorem weilLift_eq_mul_X_pow (q : R) {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) :
    weilLift q g h = weilLift q h.natDegree h * X ^ (g - h.natDegree) := by
  have := weilLift_mul q (h₁ := h) (h₂ := 1) (g₂ := g - h.natDegree) le_rfl (by simp)
  rwa [mul_one, weilLift_one, Nat.add_sub_cancel' hg] at this

/-- The Weil lift in degree `g` has degree at most `g + deg h`. -/
theorem natDegree_weilLift_le (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).natDegree ≤ g + h.natDegree := by
  rcases lt_or_ge g h.natDegree with hg | hg
  · exact (natDegree_weilLift_le_two_mul q g h).trans (by omega)
  rw [weilLift_eq_mul_X_pow q hg]
  exact (natDegree_mul_le_of_le (natDegree_weilLift_le_two_mul q _ h)
    (natDegree_X_pow_le _)).trans (by omega)

/-- For `deg h ≤ g`, the coefficient of `X ^ (g + deg h)` in the Weil lift is the leading
coefficient of `h`. -/
theorem coeff_weilLift_add_natDegree (q : R) {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) :
    (weilLift q g h).coeff (g + h.natDegree) = h.leadingCoeff := by
  rw [weilLift_eq_mul_X_pow q hg,
    show g + h.natDegree = 2 * h.natDegree + (g - h.natDegree) by omega, coeff_mul_X_pow,
    coeff_two_mul_weilLift, coeff_natDegree]

/-- The Weil lift of a nonzero `h` with `deg h ≤ g` is not zero. -/
theorem weilLift_ne_zero (q : R) {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) (h0 : h ≠ 0) :
    weilLift q g h ≠ 0 := fun H ↦ by
  have htop := coeff_weilLift_add_natDegree q hg
  rw [H, coeff_zero] at htop
  exact leadingCoeff_ne_zero.2 h0 htop.symm

/-- For a nonzero `h` with `deg h ≤ g`, the Weil lift has degree `g + deg h`. -/
theorem natDegree_weilLift (q : R) {g : ℕ} {h : R[X]} (hg : h.natDegree ≤ g) (h0 : h ≠ 0) :
    (weilLift q g h).natDegree = g + h.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_weilLift_le q g h) <| by
    rw [coeff_weilLift_add_natDegree q hg]
    exact leadingCoeff_ne_zero.2 h0

/-- **The Weil lift is monic** when the coefficient of `X ^ g` in `h` is `1`, for instance when
`h` is monic of degree `g`. -/
theorem monic_weilLift {q : R} {g : ℕ} {h : R[X]} (hh : h.coeff g = 1) :
    (weilLift q g h).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one (2 * g) (natDegree_weilLift_le_two_mul q g h)
    (by rwa [coeff_two_mul_weilLift])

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
