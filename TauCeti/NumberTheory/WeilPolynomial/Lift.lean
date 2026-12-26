/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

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
* `TauCeti.weilLift_eq_aeval_homogenize`: the Weil lift is the value of the homogenization
  `Polynomial.homogenize h g` at `(X ^ 2 + q, X)`.
* `TauCeti.weilLift_mul`: the Weil lift is multiplicative, adding the degree bounds.
* `TauCeti.weilLift_multiset_prod_X_sub_C`: the Weil lift of `∏ (T - u)` is `∏ (X ^ 2 - u X + q)`.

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

/-- **The Weil lift is additive.** -/
@[simp]
theorem weilLift_add (q : R) (g : ℕ) (h₁ h₂ : R[X]) :
    weilLift q g (h₁ + h₂) = weilLift q g h₁ + weilLift q g h₂ := by
  simp only [weilLift_def, coeff_add, C_add, add_mul, sum_add_distrib]

/-- The Weil lift of `0` is `0`. -/
@[simp]
theorem weilLift_zero (q : R) (g : ℕ) : weilLift q g 0 = 0 := by
  simp [weilLift_def]

/-- **The Weil lift of a monomial**: for `m ≤ g`, the Weil lift of `c T ^ m` is
`c (X ^ 2 + q) ^ m X ^ (g - m)`. -/
theorem weilLift_C_mul_X_pow (q c : R) {g m : ℕ} (hm : m ≤ g) :
    weilLift q g (C c * X ^ m) = C c * (X ^ 2 + C q) ^ m * X ^ (g - m) := by
  rw [weilLift_def, sum_eq_single_of_mem m (mem_range.2 (Nat.lt_succ_of_le hm))]
  · simp
  · intro i _ hi
    simp [hi]

/-- **The Weil lift of a constant** `c` is `c X ^ g`. -/
@[simp]
theorem weilLift_C (q c : R) (g : ℕ) : weilLift q g (C c) = C c * X ^ g := by
  simpa using weilLift_C_mul_X_pow q c g.zero_le

/-- **The Weil lift through homogenization**: the Weil lift of `h` is the value at `(X ^ 2 + q, X)`
of the homogeneous bivariate polynomial `Polynomial.homogenize h g` of degree `g`. (Both sides
only see the coefficients of `h` in degrees at most `g`.) -/
theorem weilLift_eq_aeval_homogenize (q : R) (g : ℕ) (h : R[X]) :
    weilLift q g h = MvPolynomial.aeval ![X ^ 2 + C q, X] (h.homogenize g) := by
  induction h using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [weilLift_add, homogenize_add, map_add, h₁, h₂]
  | monomial m c =>
    rcases le_or_gt m g with hm | hm
    · rw [← C_mul_X_pow_eq_monomial, weilLift_C_mul_X_pow q c hm, homogenize_C_mul,
        homogenize_X_pow hm]
      simp [mul_assoc]
    · rw [homogenize_monomial_of_lt hm, map_zero, weilLift_def]
      refine sum_eq_zero fun i hi ↦ ?_
      have hmi : m ≠ i := by
        have := mem_range.1 hi
        omega
      simp [coeff_monomial, hmi]

/-- **The Weil lift is multiplicative**: for `deg h₁ ≤ g₁` and `deg h₂ ≤ g₂`, the Weil lift of
`h₁ * h₂` at `g₁ + g₂` is the product of the Weil lifts. -/
theorem weilLift_mul (q : R) {g₁ g₂ : ℕ} {h₁ h₂ : R[X]} (hg₁ : h₁.natDegree ≤ g₁)
    (hg₂ : h₂.natDegree ≤ g₂) :
    weilLift q (g₁ + g₂) (h₁ * h₂) = weilLift q g₁ h₁ * weilLift q g₂ h₂ := by
  rw [weilLift_eq_aeval_homogenize, homogenize_mul _ _ hg₁ hg₂, map_mul,
    ← weilLift_eq_aeval_homogenize, ← weilLift_eq_aeval_homogenize]

/-- **The Weil lift commutes with a change of coefficients.** -/
@[simp]
theorem map_weilLift {S : Type*} [CommSemiring S] (f : R →+* S) (q : R) (g : ℕ) (h : R[X]) :
    (weilLift q g h).map f = weilLift (f q) g (h.map f) := by
  simp [weilLift_def, Polynomial.map_sum, coeff_map]

section CommRing

variable {R : Type*} [CommRing R]

/-- **The Weil lift of a linear factor**: the Weil lift of `T - u` at `g = 1` is the quadratic
`X ^ 2 - u X + q`. -/
@[simp]
theorem weilLift_X_sub_C (q u : R) : weilLift q 1 (X - C u) = X ^ 2 - C u * X + C q := by
  simp only [weilLift_def, sum_range_succ, range_zero, sum_empty, coeff_sub, coeff_X_zero,
    coeff_C_zero, coeff_X_one, coeff_C_succ]
  simp only [C_sub, C_0, C_1]
  ring

/-- **The Weil lift of a split polynomial**: the Weil lift of `∏_{u ∈ s} (T - u)` at
`g = card s` is `∏_{u ∈ s} (X ^ 2 - u X + q)`. -/
theorem weilLift_multiset_prod_X_sub_C (q : R) (s : Multiset R) :
    weilLift q (Multiset.card s) (s.map fun u ↦ X - C u).prod =
      (s.map fun u ↦ X ^ 2 - C u * X + C q).prod := by
  nontriviality R
  induction s using Multiset.induction_on with
  | empty => simpa using weilLift_C q 1 0
  | cons u s ih =>
    rw [Multiset.card_cons, add_comm (Multiset.card s) 1, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, weilLift_mul q (natDegree_X_sub_C_le u)
        (natDegree_multiset_prod_X_sub_C_eq_card s).le, weilLift_X_sub_C, ih]

end CommRing

end TauCeti
