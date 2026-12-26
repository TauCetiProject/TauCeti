/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Lift
public import TauCeti.RingTheory.Polynomial.Dickson
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Symmetric Weil polynomials and the real Weil polynomial

The Weil polynomial `P = ∑ a_j T^j` of a curve of genus `g` over `𝔽_q` has degree `2 g` and
satisfies the functional equation `q ^ j * a_j = q ^ g * a_{2g - j}` for all `j ≤ 2 g`. This file
defines this symmetry condition and the real Weil polynomial
`h_P = C a_g + ∑_{i=1}^{g} C a_{g+i} * dickson 1 q i`, built from Mathlib's Dickson polynomials of
the first kind with parameter `q`, and proves that `P(T) = T ^ g * h_P(T + q / T)` for `0 < q` and
symmetric `P`.

If moreover `P` is monic and `h_P` splits over a domain `K`, for instance over an algebraically
closed field, then `P = ∏_u (X ^ 2 - u X + q)` over `K`, the product over the roots `u` of `h_P`
with multiplicity. So over an algebraically closed field the roots of `P` come in pairs `α`,
`q / α`, one pair for each root `u = α + q / α` of `h_P`; and a root `s` of `P` with
`s ^ 2 = q ≠ 0` has twice the multiplicity of the root `2 s` of `h_P`.

## Main definitions

* `TauCeti.IsWeilSymmetric q g P`: `P` has degree `2 g` and
  `q ^ j * P.coeff j = q ^ g * P.coeff (2 g - j)` for all `j ≤ 2 g`.
* `TauCeti.realWeilPolynomial q g P`: the real Weil polynomial
  `C (P.coeff g) + ∑ i ∈ Icc 1 g, C (P.coeff (g + i)) * dickson 1 q i`.

## Main statements

* `TauCeti.IsWeilSymmetric.coeff_zero_eq`: for symmetric `P`, `P.coeff 0 = q ^ g * leadingCoeff P`;
  `TauCeti.IsWeilSymmetric.coeff_zero_of_monic`: a monic symmetric `P` has constant term `q ^ g`.
* `TauCeti.IsWeilSymmetric.eq_of_coeff_add_eq`: for `0 < q`, two `q`-symmetric polynomials of genus
  `g` with equal coefficients in the degrees `g, …, 2 g` are equal;
  `TauCeti.IsWeilSymmetric.eq_of_coeff_two_mul_sub_eq`: in the monic case, the coefficients of
  `X ^ (2 g - j)` for `1 ≤ j ≤ g` suffice.
* `TauCeti.IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`: for `0 < q`, symmetric `P` and `x * y = q`
  in a commutative ring, `P(x) = x ^ g * h_P(x + y)`.
* `TauCeti.IsWeilSymmetric.pow_mul_aeval_eq`: for symmetric `P` and `x * y = q`,
  `x ^ (2 g) * P(y) = q ^ g * P(x)`; for `0 < q` this is `P(T) = T ^ (2 g) * P(q / T) / q ^ g`.
* `TauCeti.realWeilPolynomial_spec`: for `0 < q` and symmetric `P`, `P` is the Weil lift
  `TauCeti.weilLift q g h_P`, the polynomial `T ^ g * h_P(T + q / T)` with the powers of `T`
  cleared.
* `TauCeti.monic_realWeilPolynomial`, `TauCeti.natDegree_realWeilPolynomial`: if the coefficient
  of `X ^ (2 g)` in `P` is `1` (for instance, `P` is monic of degree `2 g`), then `h_P` is monic of
  degree `g`.
* `TauCeti.IsWeilSymmetric.map_eq_prod_aroots_realWeilPolynomial`: for `0 < q` and a monic
  `q`-symmetric `P` of genus `g` whose real Weil polynomial splits over a domain `K`,
  `P = ∏_{u ∈ h_P.aroots K} (X ^ 2 - u X + q)`.
* `TauCeti.IsWeilSymmetric.aroots_eq_bind`: under the same hypotheses, the roots of `P` in `K` are
  the roots of the quadratics `X ^ 2 - u X + q`, for `u` running over the roots of `h_P` in `K`.
* `TauCeti.IsWeilSymmetric.exists_aroots_eq_add_map_div`: over an algebraically closed field `K`,
  there is a multiset `S` with `P.aroots K = S + S.map (q / ·)` and
  `h_P.aroots K = S.map (fun α ↦ α + q / α)`: one root of `P` from each reciprocal pair.
* `TauCeti.IsWeilSymmetric.count_aroots_eq_two_mul`: if `h_P` splits over `K`, `s * s = q` and
  `q ≠ 0` in `K`, the multiplicity of `s` as a root of `P` is twice that of `2 s` as a root of
  `h_P`; for `s = ±√q`, a root `±√q` of `P` of multiplicity `2 m` gives the root `±2 √q` of `h_P`
  of multiplicity `m`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial Finset

/-- A polynomial `P` over `ℤ` is **`q`-symmetric of genus `g`** if it has degree `2 g` and its
coefficients satisfy the functional equation `q ^ j * P.coeff j = q ^ g * P.coeff (2 g - j)` for
all `j ≤ 2 g`. The Weil polynomial of a curve of genus `g` over `𝔽_q` has this shape. -/
def IsWeilSymmetric (q g : ℕ) (P : ℤ[X]) : Prop :=
  P.natDegree = 2 * g ∧ ∀ j ≤ 2 * g, (q : ℤ) ^ j * P.coeff j = (q : ℤ) ^ g * P.coeff (2 * g - j)

/-- The **real Weil polynomial** `h_P = C a_g + ∑_{i=1}^{g} C a_{g+i} * dickson 1 q i` of a
polynomial `P = ∑ a_j T^j`, where `dickson 1 q i` is the Dickson polynomial of the first kind with
parameter `q`. For `P` symmetric of genus `g` and `0 < q`, it satisfies
`P(T) = T ^ g * h_P(T + q / T)` (`IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`,
`realWeilPolynomial_spec`). -/
noncomputable def realWeilPolynomial (q g : ℕ) (P : ℤ[X]) : ℤ[X] :=
  C (P.coeff g) + ∑ i ∈ Finset.Icc 1 g, C (P.coeff (g + i)) * dickson 1 (q : ℤ) i

variable {q g : ℕ} {P : ℤ[X]}

/-- The defining condition of `IsWeilSymmetric`. -/
theorem isWeilSymmetric_iff : IsWeilSymmetric q g P ↔ P.natDegree = 2 * g ∧
    ∀ j ≤ 2 * g, (q : ℤ) ^ j * P.coeff j = (q : ℤ) ^ g * P.coeff (2 * g - j) := by
  rw [IsWeilSymmetric]

/-- The defining formula of `realWeilPolynomial`. -/
theorem realWeilPolynomial_def (q g : ℕ) (P : ℤ[X]) : realWeilPolynomial q g P =
    C (P.coeff g) + ∑ i ∈ Finset.Icc 1 g, C (P.coeff (g + i)) * dickson 1 (q : ℤ) i := by
  rw [realWeilPolynomial]

/-- A `q`-symmetric polynomial of genus `g` has degree `2 g`. -/
theorem IsWeilSymmetric.natDegree_eq (hP : IsWeilSymmetric q g P) : P.natDegree = 2 * g :=
  (isWeilSymmetric_iff.1 hP).1

/-- The functional equation `q ^ j * P.coeff j = q ^ g * P.coeff (2 g - j)` of a `q`-symmetric
polynomial of genus `g`, for `j ≤ 2 g`. -/
theorem IsWeilSymmetric.pow_mul_coeff (hP : IsWeilSymmetric q g P) {j : ℕ} (hj : j ≤ 2 * g) :
    (q : ℤ) ^ j * P.coeff j = (q : ℤ) ^ g * P.coeff (2 * g - j) :=
  (isWeilSymmetric_iff.1 hP).2 j hj

/-- **The constant term of a symmetric polynomial** is `q ^ g` times its leading coefficient. -/
theorem IsWeilSymmetric.coeff_zero_eq (hP : IsWeilSymmetric q g P) :
    P.coeff 0 = (q : ℤ) ^ g * P.leadingCoeff := by
  simpa [leadingCoeff, hP.natDegree_eq] using hP.pow_mul_coeff (Nat.zero_le _)

/-- **A monic symmetric polynomial has constant term `q ^ g`.** -/
theorem IsWeilSymmetric.coeff_zero_of_monic (hP : IsWeilSymmetric q g P) (hm : P.Monic) :
    P.coeff 0 = (q : ℤ) ^ g := by
  rw [hP.coeff_zero_eq, hm.leadingCoeff, mul_one]

/-- For `0 < q`, the coefficients of a symmetric polynomial below the middle degree `g` are
determined by those above it: `P.coeff (g - i) = q ^ i * P.coeff (g + i)` for `i ≤ g`. -/
theorem IsWeilSymmetric.coeff_sub_eq (hq : 0 < q) (hP : IsWeilSymmetric q g P) {i : ℕ}
    (hi : i ≤ g) : P.coeff (g - i) = (q : ℤ) ^ i * P.coeff (g + i) := by
  have h := hP.pow_mul_coeff (j := g - i) (by omega)
  have hpow : (q : ℤ) ^ g = q ^ (g - i) * q ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [show 2 * g - (g - i) = g + i by omega, hpow, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hq.ne')) h

/-- **A symmetric polynomial is determined by its upper half.** For `0 < q`, two `q`-symmetric
polynomials of genus `g` with the same coefficient of `X ^ (g + i)` for every `i ≤ g` are
equal. -/
theorem IsWeilSymmetric.eq_of_coeff_add_eq {Q : ℤ[X]} (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hQ : IsWeilSymmetric q g Q) (h : ∀ i ≤ g, P.coeff (g + i) = Q.coeff (g + i)) : P = Q := by
  ext n
  rcases le_or_gt g n with hn | hn
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rcases le_or_gt i g with hi | hi
    · exact h i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree_eq]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hQ.natDegree_eq]; omega)]
  · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ g, n = g - i := ⟨g - n, by omega, by omega⟩
    rw [hP.coeff_sub_eq hq hi, hQ.coeff_sub_eq hq hi, h i hi]

/-- **The coefficient prefix determines a monic symmetric polynomial.** For `0 < q`, two monic
`q`-symmetric polynomials of genus `g` with the same coefficient of `X ^ (2 g - j)` for every
`1 ≤ j ≤ g` are equal. -/
theorem IsWeilSymmetric.eq_of_coeff_two_mul_sub_eq {Q : ℤ[X]} (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) (hQ : IsWeilSymmetric q g Q) (hPm : P.Monic) (hQm : Q.Monic)
    (h : ∀ j, 1 ≤ j → j ≤ g → P.coeff (2 * g - j) = Q.coeff (2 * g - j)) : P = Q := by
  refine hP.eq_of_coeff_add_eq hq hQ fun i hi ↦ ?_
  rcases hi.eq_or_lt with rfl | hi'
  · rw [← two_mul]
    conv_lhs => rw [← hP.natDegree_eq]
    conv_rhs => rw [← hQ.natDegree_eq]
    rw [hPm.coeff_natDegree, hQm.coeff_natDegree]
  · have key := h (g - i) (by omega) (by omega)
    rwa [(by omega : 2 * g - (g - i) = g + i)] at key

/-- **The real Weil polynomial has degree at most `g`.** -/
theorem natDegree_realWeilPolynomial_le (q g : ℕ) (P : ℤ[X]) :
    (realWeilPolynomial q g P).natDegree ≤ g := by
  rw [realWeilPolynomial_def]
  refine natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (Nat.zero_le _))
    (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_dickson_le 1 _ i).trans (mem_Icc.1 hi).2)

/-- **The coefficient of `X ^ g` in the real Weil polynomial** is `P.coeff (2 g)`, the leading
coefficient of `P` when `P` has degree `2 g`. -/
@[simp]
theorem coeff_realWeilPolynomial_self (q g : ℕ) (P : ℤ[X]) :
    (realWeilPolynomial q g P).coeff g = P.coeff (2 * g) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [realWeilPolynomial_def]
  rw [realWeilPolynomial_def, coeff_add, coeff_C_of_ne_zero hg.ne', zero_add, finsetSum_coeff,
    sum_eq_single_of_mem g (mem_Icc.2 ⟨hg, le_rfl⟩)]
  · rw [coeff_C_mul, coeff_dickson_self 1 _ hg.ne', mul_one, two_mul]
  · intro i hi hne
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((natDegree_dickson_le 1 _ i).trans_lt
      (lt_of_le_of_ne (mem_Icc.1 hi).2 hne)), mul_zero]

/-- **The real Weil polynomial is monic** when the coefficient of `X ^ (2 g)` in `P` is `1`, for
instance when `P` is monic of degree `2 g`. -/
theorem monic_realWeilPolynomial (hP : P.coeff (2 * g) = 1) :
    (realWeilPolynomial q g P).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one g (natDegree_realWeilPolynomial_le q g P)
    (by rw [coeff_realWeilPolynomial_self, hP])

/-- **The real Weil polynomial has degree `g`** when the coefficient of `X ^ (2 g)` in `P` is
nonzero, for instance when `P` has degree `2 g`. -/
theorem natDegree_realWeilPolynomial (hP : P.coeff (2 * g) ≠ 0) :
    (realWeilPolynomial q g P).natDegree = g :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_realWeilPolynomial_le q g P)
    (by rwa [coeff_realWeilPolynomial_self])

/-- **`P(x) = x ^ g * h_P(x + y)` when `x * y = q`**: for `0 < q` and a symmetric polynomial `P`,
the value of `P` at `x` is `x ^ g` times the value of its real Weil polynomial at `x + y`, in any
commutative ring. With `y = q / x` this is `P(T) = T ^ g * h_P(T + q / T)`. -/
theorem IsWeilSymmetric.aeval_eq_pow_mul_aeval_add {A : Type*} [CommRing A] (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) {x y : A} (hxy : x * y = q) :
    aeval x P = x ^ g * aeval (x + y) (realWeilPolynomial q g P) := by
  have hD (i : ℕ) : aeval (x + y) (dickson 1 (q : ℤ) i) = x ^ i + y ^ i := by
    rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_natCast, dickson_one_eval_add hxy]
  -- the coefficients `a_{g-i}` and `a_{g+i}` pair into one Dickson term
  have hterm (i : ℕ) (hi : i ∈ Icc 1 g) : (P.coeff (g - i) : A) * x ^ (g - i) +
      (P.coeff (g + i) : A) * x ^ (g + i) =
      x ^ g * ((P.coeff (g + i) : A) * (x ^ i + y ^ i)) := by
    rw [hP.coeff_sub_eq hq (mem_Icc.1 hi).2]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.1 hi).2
    have hp : x ^ i * y ^ i = (q : A) ^ i := by rw [← mul_pow, hxy]
    rw [Nat.add_sub_cancel_left]
    push_cast
    linear_combination -(P.coeff (i + m + i) : A) * x ^ m * hp
  -- split `∑_{j ≤ 2g}` into the middle term and the pairs `j = g - i`, `2 g - j = g + i`
  have hsplit : ∑ j ∈ range (2 * g + 1), (P.coeff j : A) * x ^ j = (P.coeff g : A) * x ^ g +
      ∑ i ∈ Icc 1 g, ((P.coeff (g - i) : A) * x ^ (g - i) +
        (P.coeff (g + i) : A) * x ^ (g + i)) := by
    rw [sum_range_two_mul_add_one_eq_sum_add_add, add_comm]
    congr 1
    refine sum_nbij' (g - ·) (g - ·) (fun j hj ↦ by simp only [mem_range, mem_Icc] at *; omega)
      (fun i hi ↦ by simp only [mem_range, mem_Icc] at *; omega)
      (fun j hj ↦ by simp only [mem_range, mem_Icc] at *; omega)
      (fun i hi ↦ by simp only [mem_Icc] at *; omega) fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [Nat.sub_sub_self hj.le, show g + (g - j) = 2 * g - j by omega]
  rw [aeval_eq_sum_range, hP.natDegree_eq]
  simp only [zsmul_eq_mul]
  rw [hsplit, sum_congr rfl hterm, realWeilPolynomial_def]
  simp only [map_add, map_sum, map_mul, aeval_C, algebraMap_int_eq, Int.coe_castRingHom, hD]
  rw [mul_add, mul_sum]
  ring

/-- **The functional equation in evaluated form**: for a symmetric polynomial `P` of genus `g`
and `x * y = q` in a commutative ring, `x ^ (2 g) * P(y) = q ^ g * P(x)`. With `y = q / x`, for
instance `x = X` in `RatFunc ℚ`, this is `T ^ (2 g) * P(q / T) = q ^ g * P(T)`. -/
theorem IsWeilSymmetric.pow_mul_aeval_eq {A : Type*} [CommRing A] (hP : IsWeilSymmetric q g P)
    {x y : A} (hxy : x * y = q) : x ^ (2 * g) * aeval y P = (q : A) ^ g * aeval x P := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, hP.natDegree_eq, mul_sum, mul_sum]
  -- match the term `a_j y ^ j` on the left with the term `a_{2g-j} x ^ (2g-j)` on the right
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ 2 * g := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hc : (q : A) ^ j * (P.coeff j : A) = (q : A) ^ g * (P.coeff (2 * g - j) : A) := by
    exact_mod_cast congrArg (Int.cast : ℤ → A) (hP.pow_mul_coeff hj)
  have hp : x ^ j * y ^ j = (q : A) ^ j := by rw [← mul_pow, hxy]
  rw [Nat.add_sub_cancel, ← pow_sub_mul_pow x hj]
  simp only [zsmul_eq_mul]
  linear_combination ((P.coeff j : A) * x ^ (2 * g - j)) * hp + x ^ (2 * g - j) * hc

/-- **The defining identity of the real Weil polynomial**, as a polynomial identity: for `0 < q`
and `P` symmetric of genus `g`, `P` is the Weil lift
`weilLift q g h_P = ∑ i ∈ range (g + 1), C (h_P.coeff i) * (X ^ 2 + C q) ^ i * X ^ (g - i)`,
that is `P(T) = T ^ g * h_P(T + q / T)` with the powers of `T` cleared. -/
theorem realWeilPolynomial_spec (hq : 0 < q) (hP : IsWeilSymmetric q g P) :
    P = weilLift (q : ℤ) g (realWeilPolynomial q g P) := by
  refine Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    (eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x (hx : x ∈ ({0}ᶜ : Set ℚ)) ↦ ?_)
      (Set.finite_singleton (0 : ℚ)).infinite_compl))
  obtain ⟨y, hxy⟩ : ∃ y : ℚ, x * y = q :=
    ⟨q / x, mul_div_cancel₀ _ (Set.mem_compl_singleton_iff.1 hx)⟩
  -- both sides take the value `x ^ g * h_P(x + y)` at `x`
  simp only [Set.mem_ofPred_eq, eval_map_algebraMap]
  rw [hP.aeval_eq_pow_mul_aeval_add hq hxy, aeval_weilLift (natDegree_realWeilPolynomial_le q g P)
    (by rw [hxy, map_natCast])]

section Roots

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **The factorization through the real Weil polynomial.** For `0 < q` and a monic `q`-symmetric
polynomial `P` of genus `g` whose real Weil polynomial `h_P` splits over a domain `K`,
`P = ∏_u (X ^ 2 - u X + q)`, the product over the roots `u` of `h_P` in `K` with multiplicity. Over
an algebraically closed field, `h_P` splits by `IsAlgClosed.splits`. -/
theorem IsWeilSymmetric.map_eq_prod_aroots_realWeilPolynomial (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) (hm : P.Monic)
    (hs : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Splits) :
    P.map (algebraMap ℤ K) =
      (((realWeilPolynomial q g P).aroots K).map fun u ↦ X ^ 2 - C u * X + C (q : K)).prod := by
  have h2g : P.coeff (2 * g) = 1 := hP.natDegree_eq ▸ hm.coeff_natDegree
  have hh : (realWeilPolynomial q g P).Monic := monic_realWeilPolynomial h2g
  -- `h_P` has `g` roots in `K`
  have hcard : Multiset.card ((realWeilPolynomial q g P).aroots K) = g := by
    rw [aroots_def, ← hs.natDegree_eq_card_roots, hh.natDegree_map,
      natDegree_realWeilPolynomial (h2g ▸ one_ne_zero)]
  -- so the Weil lift `P` of `h_P` is the product of the Weil lifts of the linear factors
  calc P.map (algebraMap ℤ K)
      = (weilLift (q : ℤ) g (realWeilPolynomial q g P)).map (algebraMap ℤ K) := by
        rw [← realWeilPolynomial_spec hq hP]
    _ = weilLift (q : K) (Multiset.card ((realWeilPolynomial q g P).aroots K))
          (((realWeilPolynomial q g P).aroots K).map fun u ↦ X - C u).prod := by
        rw [map_weilLift, map_natCast, hcard, aroots_def, ← hs.eq_prod_roots_of_monic (hh.map _)]
    _ = _ := weilLift_multiset_prod_X_sub_C _ _

/-- **The roots of a symmetric polynomial through its real Weil polynomial.** For `0 < q` and a
monic `q`-symmetric polynomial `P` of genus `g` whose real Weil polynomial `h_P` splits over a
domain `K`, the roots of `P` in `K` are the roots of the quadratics `X ^ 2 - u X + q`, for `u`
running over the roots of `h_P` with multiplicity. -/
theorem IsWeilSymmetric.aroots_eq_bind (hq : 0 < q) (hP : IsWeilSymmetric q g P) (hm : P.Monic)
    (hs : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Splits) :
    P.aroots K = ((realWeilPolynomial q g P).aroots K).bind
      fun u ↦ (X ^ 2 - C u * X + C (q : K)).roots := by
  rw [aroots_def, hP.map_eq_prod_aroots_realWeilPolynomial hq hm hs, roots_multiset_prod,
    Multiset.bind_map]
  -- each quadratic factor is monic, hence nonzero
  rw [Multiset.mem_map]
  exact fun ⟨u, _, hu⟩ ↦ (isMonicOfDegree_sub_add_two u (q : K)).ne_zero hu

/-- **The square roots of `q` among the roots.** For a monic `q`-symmetric polynomial `P` of genus
`g` whose real Weil polynomial `h_P` splits over a domain `K` in which `q ≠ 0`, and `s ∈ K` with
`s * s = q`, the multiplicity of `s` as a root of `P` is twice the multiplicity of `2 s` as a root
of `h_P`. For `s = ±√q` in `ℂ`: a root `±√q` of `P` of multiplicity `2 m` gives the root `±2 √q` of
`h_P` of multiplicity `m`. -/
theorem IsWeilSymmetric.count_aroots_eq_two_mul [DecidableEq K] (hqK : (q : K) ≠ 0)
    (hP : IsWeilSymmetric q g P) (hm : P.Monic)
    (hs : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Splits) {s : K} (hsq : s * s = q) :
    (P.aroots K).count s = 2 * ((realWeilPolynomial q g P).aroots K).count (2 * s) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ hqK (by rw [h, Nat.cast_zero])
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hqK (by rw [← hsq, zero_mul])
  -- the quadratic factor for `u` has `s` as a double root if `u = 2 s`, and not at all otherwise
  have hcount (u : K) :
      (X ^ 2 - C u * X + C (q : K)).roots.count s = if 2 * s = u then 2 else 0 := by
    split_ifs with hu
    · rw [roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff.2 ⟨by rw [← hu, two_mul], hsq.symm⟩]
      simp
    · rw [Multiset.count_eq_zero, mem_roots', not_and_or, not_not]
      refine Or.inr fun h ↦ hu ?_
      simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
      have : s * (2 * s - u) = 0 := by linear_combination h + hsq
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs0)
  rw [hP.aroots_eq_bind hq hm hs, Multiset.count_bind]
  simp_rw [hcount]
  induction ((realWeilPolynomial q g P).aroots K) using Multiset.induction_on with
  | empty => simp
  | cons u t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    split_ifs <;> omega

end Roots

section IsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, `X ^ 2 - u X + c` has a root `x`, so `x * (u - x) = c`;
when `c = 0` the root may be taken to be `u`, and in all cases `u - x = c / x`. -/
private theorem exists_mul_sub_eq_and_sub_eq_div (u c : K) :
    ∃ x : K, x * (u - x) = c ∧ u - x = c / x := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨u, by simp⟩
  have h2 := isMonicOfDegree_sub_add_two u c
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C u * X + C c) <| by
    rw [degree_eq_natDegree h2.ne_zero, h2.natDegree_eq]
    exact two_ne_zero
  have hx : x * (u - x) = c := by
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    linear_combination -hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hx.symm)
  exact ⟨x, hx, by rw [eq_div_iff hx0, mul_comm, hx]⟩

/-- **The roots of the real Weil polynomial are the `α + q / α`, one per reciprocal pair.** For
`0 < q` and a monic `q`-symmetric polynomial `P` of genus `g`, over an algebraically closed field
`K`, there is a multiset `S`, consisting of one root from each pair `α`, `q / α` of roots of `P`,
such that `P.aroots K = S + S.map (q / ·)` and `h_P.aroots K = S.map (fun α ↦ α + q / α)`. -/
theorem IsWeilSymmetric.exists_aroots_eq_add_map_div (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) : ∃ S : Multiset K, P.aroots K = S + S.map (fun α ↦ (q : K) / α) ∧
      (realWeilPolynomial q g P).aroots K = S.map fun α ↦ α + (q : K) / α := by
  choose x hx hdiv using fun u : K ↦ exists_mul_sub_eq_and_sub_eq_div u (q : K)
  have hroots (u : K) : (X ^ 2 - C u * X + C (q : K)).roots = {x u, u - x u} :=
    roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff.2 ⟨(add_sub_cancel _ _).symm, (hx u).symm⟩
  refine ⟨((realWeilPolynomial q g P).aroots K).map x, ?_, ?_⟩
  · rw [hP.aroots_eq_bind hq hm (IsAlgClosed.splits _), Multiset.map_map]
    simp_rw [hroots, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.bind_add,
      Multiset.bind_singleton, Function.comp_def, ← hdiv]
  · simp [← hdiv]

end IsAlgClosed

end TauCeti
