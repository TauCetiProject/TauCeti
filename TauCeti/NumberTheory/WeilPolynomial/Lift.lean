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
import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Homogenize.Basic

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
* `TauCeti.rootMultiplicity_weilLift`: over a domain, if `s * s = q` and `s ≠ 0`, then `s` is a
  root of the Weil lift of `h` of twice the multiplicity of the root `2 s` of `h`.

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

/-- **The Weil lift commutes with multiplication by a constant.** -/
@[simp]
theorem weilLift_C_mul (q c : R) (g : ℕ) (h : R[X]) :
    weilLift q g (C c * h) = C c * weilLift q g h := by
  simp only [weilLift_def, coeff_C_mul, C_mul, mul_sum, mul_assoc]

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

/-- The Weil lift of `1` is `X ^ g`. -/
@[simp]
theorem weilLift_one (q : R) (g : ℕ) : weilLift q g 1 = X ^ g := by
  simpa using weilLift_C q 1 g

/-- **The Weil lift through homogenization**: the Weil lift of `h` is the value at `(X ^ 2 + q, X)`
of the homogeneous bivariate polynomial `Polynomial.homogenize h g` of degree `g`. (Both sides
only see the coefficients of `h` in degrees at most `g`.) -/
theorem weilLift_eq_aeval_homogenize (q : R) (g : ℕ) (h : R[X]) :
    weilLift q g h = MvPolynomial.aeval ![X ^ 2 + C q, X] (h.homogenize g) := by
  rw [weilLift_def, aeval_homogenize_eq_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [mul_assoc]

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

/-- **The Weil lift commutes with negation.** -/
@[simp]
theorem weilLift_neg (q : R) (g : ℕ) (h : R[X]) : weilLift q g (-h) = -weilLift q g h := by
  simp only [weilLift_def, coeff_neg, C_neg, neg_mul, sum_neg_distrib]

/-- **The Weil lift commutes with subtraction.** -/
@[simp]
theorem weilLift_sub (q : R) (g : ℕ) (h₁ h₂ : R[X]) :
    weilLift q g (h₁ - h₂) = weilLift q g h₁ - weilLift q g h₂ := by
  simp only [sub_eq_add_neg, weilLift_add, weilLift_neg]

/-- **The Weil lift of a linear factor**: the Weil lift of `T - u` at `g = 1` is the quadratic
`X ^ 2 - u X + q`. -/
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
  rw [weilLift_eq_aeval_homogenize, homogenize_multiset_prod_X_sub_C, map_multiset_prod,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun u _ ↦ ?_)
  simp only [Function.comp_apply, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq]
  ring

/-- **Square roots of `q` among the roots of the Weil lift.** Over a domain, for `deg h ≤ g`,
`s * s = q` and `s ≠ 0`, the multiplicity of `s` as a root of the Weil lift of `h` is twice the
multiplicity of `2 s` as a root of `h`: near `X = s`, `X + q / X - 2 s = (X - s) ^ 2 / X`. -/
theorem rootMultiplicity_weilLift [IsDomain R] {q s : R} {g : ℕ} {h : R[X]}
    (hg : h.natDegree ≤ g) (hsq : s * s = q) (hs0 : s ≠ 0) :
    (weilLift q g h).rootMultiplicity s = 2 * h.rootMultiplicity (2 * s) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  -- write `h = (T - 2 s) ^ m * k` with `k(2 s) ≠ 0`
  obtain ⟨k, hhk, hk⟩ : ∃ k : R[X], (X - C (2 * s)) ^ h.rootMultiplicity (2 * s) * k = h ∧
      k.eval (2 * s) ≠ 0 :=
    ⟨_, pow_mul_divByMonic_rootMultiplicity_eq h _,
      eval_divByMonic_pow_rootMultiplicity_ne_zero _ hh⟩
  generalize h.rootMultiplicity (2 * s) = m at hhk ⊢
  subst hhk
  have hk0 : k ≠ 0 := fun h0 ↦ hk (by rw [h0, eval_zero])
  have hdeg : m + k.natDegree ≤ g := by
    rwa [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hk0, natDegree_pow, natDegree_X_sub_C,
      mul_one] at hg
  -- the Weil lift of `(T - 2 s) ^ m` is `(X - s) ^ (2 m)`
  have hpow : weilLift q m ((X - C (2 * s)) ^ m) = (X - C s) ^ (2 * m) := by
    have := weilLift_multiset_prod_X_sub_C q (Multiset.replicate m (2 * s))
    simp only [Multiset.card_replicate, Multiset.map_replicate, Multiset.prod_replicate] at this
    rw [this, pow_mul, ← hsq]
    congr 1
    simp only [map_mul, map_ofNat]
    ring
  -- the Weil lift of `k` does not vanish at `s`
  have hW : (weilLift q (g - m) k).eval s ≠ 0 := by
    have := aeval_weilLift (A := R) (x := s) (y := s) (by omega : k.natDegree ≤ g - m)
      (by rw [hsq, Algebra.algebraMap_self_apply])
    rw [coe_aeval_eq_eval, coe_aeval_eq_eval] at this
    rw [this, ← two_mul]
    exact mul_ne_zero (pow_ne_zero _ hs0) hk
  have hW0 : weilLift q (g - m) k ≠ 0 := fun h0 ↦ hW (by rw [h0, eval_zero])
  rw [show g = m + (g - m) by omega, weilLift_mul q (natDegree_pow_le_of_le m
      (natDegree_X_sub_C_le _) |>.trans (mul_one m).le) (by omega), hpow,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero s)) hW0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hW, add_zero]

end CommRing

end TauCeti
