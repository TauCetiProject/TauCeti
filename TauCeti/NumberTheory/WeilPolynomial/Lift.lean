/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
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
  rw [← hxy, show x ^ 2 + x * y = x * (x + y) by ring, mul_pow, ← pow_sub_mul_pow x hi]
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

end TauCeti
