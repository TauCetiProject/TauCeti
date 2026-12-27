/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finsupp.Weight
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Values of polynomials on the Boolean cube

Let `D` be a polynomial over an integral domain in the finitely many variables `E`, with total
degree less than the number of variables. If `D` is nonzero at `0`, then `D` is nonzero at some
other point of `{0, 1} ^ E`. The proof applies the Combinatorial Nullstellensatz to
`D - c ∏ e, (X e - 1)`, with the constant `c` chosen so that this polynomial vanishes at `0`.

If a polynomial over a commutative ring has degree at most `1` in each variable, then the
coefficient of a product of distinct variables is an alternating sum of values on the cube.

## Main statements

* `MvPolynomial.exists_ne_zero_zero_one_eval_ne_zero_of_totalDegree_lt_card`: the nonvanishing
  statement above.
* `MvPolynomial.coeff_indicator_eq_sum_powerset_eval`: over a commutative ring, if a polynomial
  has degree at most `1` in each variable, then its coefficient of `∏ i ∈ S, X i` is the
  alternating sum, over the subsets of `S`, of its values at their indicator vectors.

## References

* Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999),
  7-29.
-/

public section

open Finset

namespace MvPolynomial

/-- A polynomial `D` over an integral domain, of total degree less than the number of its
variables and nonzero at `0`, is nonzero at some point of `{0, 1} ^ E` other than `0`. -/
theorem exists_ne_zero_zero_one_eval_ne_zero_of_totalDegree_lt_card {R E : Type*} [CommRing R]
    [IsDomain R] [Fintype E] {D : MvPolynomial E R} (hD : D.totalDegree < Fintype.card E)
    (h0 : eval 0 D ≠ 0) :
    ∃ x : E → R, (∀ e, x e = 0 ∨ x e = 1) ∧ (∃ e, x e = 1) ∧ eval x D ≠ 0 := by
  classical
  set c : R := eval 0 D * (-1) ^ Fintype.card E with hc
  set P := D - C c * ∏ e, (X e - C 1) with hP
  set t : E →₀ ℕ := ∑ e, Finsupp.single e 1 with ht
  have htdeg : t.degree = Fintype.card E := by simp [ht, map_sum, Finsupp.degree_single]
  have hDdeg : D.totalDegree < t.degree := htdeg ▸ hD
  have hcoeff : P.coeff t ≠ 0 := by
    have hDt : D.coeff t = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by rwa [Finsupp.degree_apply] at hDdeg)
    have hX := coeff_sum_single_prod_X_sub_C (univ : Finset E) (fun _ ↦ (1 : R)) fun e ↦ e
    rw [← ht, map_one] at hX
    have hPt : P.coeff t = -c := by simp [hP, hDt, hX]
    rw [hPt, neg_ne_zero]
    exact mul_ne_zero h0 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hPdeg : P.totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le hDdeg.le ?_)) ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, htdeg]
      simpa using totalDegree_prod_X_sub_C_le (univ : Finset E) (fun _ ↦ (1 : R)) fun e ↦ e
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.mpr hcoeff)
  obtain ⟨x, hx, hPx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t hcoeff
    hPdeg (fun _ ↦ {0, 1}) fun e ↦ by simp [ht, Finsupp.single_apply]
  replace hx : ∀ e, x e = 0 ∨ x e = 1 := by simpa using hx
  obtain ⟨e₀, he₀⟩ : ∃ e, x e = 1 := by
    by_contra! hx1
    have hx0 : x = 0 := funext fun e ↦ (hx e).resolve_right (hx1 e)
    have hX0 : eval 0 (∏ e, (X e - C 1) : MvPolynomial E R) = (-1) ^ Fintype.card E := by simp
    apply hPx
    rw [hx0, hP, map_sub, map_mul, eval_C, hX0, hc, mul_assoc, ← mul_pow]
    simp
  have hprod : (∏ e, (x e - 1)) = 0 := prod_eq_zero (mem_univ e₀) (by rw [he₀, sub_self])
  exact ⟨x, hx, ⟨e₀, he₀⟩, by simpa [hP, hprod] using hPx⟩

/-- If a polynomial `p` over a commutative ring has degree at most `1` in each variable, then for
every finite set `S` of variables the coefficient of `∏ i ∈ S, X i` in `p` is the alternating sum,
over the subsets `T` of `S`, of the values of `p` at the indicator vectors of `T`. -/
theorem coeff_indicator_eq_sum_powerset_eval {R ι : Type*} [CommRing R] {p : MvPolynomial ι R}
    (hp : p ∈ restrictDegree ι R 1) (S : Finset ι) :
    p.coeff (Finsupp.indicator S fun _ _ ↦ 1) =
      ∑ T ∈ S.powerset, (-1) ^ (#S - #T) * eval (Set.indicator T 1) p := by
  classical
  have heval (T : Finset ι) : eval (Set.indicator T 1) p =
      ∑ m ∈ p.support with m.support ⊆ T, p.coeff m := by
    refine Eq.trans ?_
      ((congrArg (aeval (1 : ι → R)) (aeval_ite_mem_eq p (T : Set ι))).trans ?_)
    · rw [comp_aeval_apply, aeval_eq_eval]
      exact congrArg (eval · p) (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [hi])
    · rw [map_sum, sum_filter]
      exact sum_congr rfl fun m _ ↦ by
        by_cases h : m.support ⊆ T <;> simp [h, aeval_monomial, Finsupp.prod]
  refine Eq.trans ?_ (((sum_subset_eq_iff (fun U ↦ ∑ m ∈ p.support with m.support = U, p.coeff m)
    fun T ↦ eval (Set.indicator T 1) p).1 (fun T ↦ by
      simp only [heval, sum_fiberwise_eq_sum_filter, mem_powerset]) S).trans
        (sum_congr rfl fun T hT ↦ ?_))
  · -- The only exponent of `p` with support `S` is the indicator of `S`.
    rw [sum_filter]
    refine ((sum_eq_single _ (fun m hm hne ↦ ite_eq_right fun h ↦ hne ?_) fun h ↦ ?_).trans
      (ite_eq_left (by ext i; simp))).symm
    · ext i
      grind [Finsupp.indicator_apply, (mem_restrictDegree _ _ _).1 hp m hm i]
    · simp [notMem_support_iff.1 h]
  · rw [card_sdiff_of_subset (mem_powerset.1 hT), zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]

end MvPolynomial
