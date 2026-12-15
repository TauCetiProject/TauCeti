/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fintype.Card

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finsupp.Weight
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Nonvanishing of polynomials of small degree on the Boolean cube

Let `D` be a polynomial over an integral domain in the finitely many variables `E`, with total
degree less than the number of variables. If `D` is nonzero at `0`, then `D` is nonzero at some
other point of `{0, 1} ^ E`. The proof applies the Combinatorial Nullstellensatz to
`D - c ∏ e, (X e - 1)`, with the constant `c` chosen so that this polynomial vanishes at `0`.

## Main statements

* `MvPolynomial.exists_ne_zero_zero_one_eval_ne_zero_of_totalDegree_lt_card`: the nonvanishing
  statement above.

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
    hPdeg (fun _ ↦ {0, 1}) fun e ↦ by simp [ht, Finset.sum_apply', Finsupp.single_apply]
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

end MvPolynomial
