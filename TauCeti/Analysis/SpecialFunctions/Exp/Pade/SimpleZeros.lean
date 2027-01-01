/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Error
public import TauCeti.RingTheory.PowerSeries.Exp.OrderBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Radical

/-!
# The zeros of the Padé approximants of the exponential are simple

Let `P` and `Q` be complex polynomials with `Q(0) ≠ 0` and `P(z) - e^z Q(z) = O(z^(n+1))` at `0`,
so that `P / Q` approximates the exponential to order `n`. Then `n` is at most the number of
distinct zeros of `P` plus the number of distinct zeros of `Q`.

The `[k/m]` Padé approximant `p_km / q_km` has order `k + m`, and its numerator and denominator have
degrees `k` and `m`. So they have `k` and `m` distinct zeros, and all of these are simple.

The formal order bound in `TauCeti.RingTheory.PowerSeries.Exp.OrderBound` adapts the
Wronskian and `divRadical` argument from Mathlib's proof of `Polynomial.abc` in
`Mathlib/NumberTheory/FLT/MasonStothers.lean`. At a root of `P` or `Q` of multiplicity `μ`,
the polynomial `P Q' - P' Q + P Q` has multiplicity at least `μ - 1`.

## Main results

* `Polynomial.le_card_roots_toFinset_add_card_roots_toFinset_of_isBigO`: the order bound for
  complex polynomials.
* `TauCeti.squarefree_expPade`: `p_km` and `q_km` are squarefree.
* `TauCeti.card_roots_toFinset_padeNum`, `TauCeti.card_roots_toFinset_padeDen`: they have `k` and
  `m` distinct zeros.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorems IV.4.11 and IV.4.12,
  pp. 57–58.
-/

public section

open Asymptotics Polynomial Topology UniqueFactorizationMonoid

namespace Polynomial

/-- **The order bound.** If `P` and `Q` are complex polynomials with `Q(0) ≠ 0` and
`P(z) - e^z Q(z) = O(z^(n+1))` at `0`, then `n` is at most the number of distinct zeros of `P`
plus the number of distinct zeros of `Q`. -/
theorem le_card_roots_toFinset_add_card_roots_toFinset_of_isBigO {P Q : ℂ[X]} {n : ℕ}
    (hQ : Q.eval 0 ≠ 0)
    (h : (fun z ↦ P.eval z - Complex.exp z * Q.eval z) =O[𝓝 0] fun z ↦ z ^ (n + 1)) :
    n ≤ P.roots.toFinset.card + Q.roots.toFinset.card := by
  rw [← (IsAlgClosed.splits P).natDegree_radical_eq_card_roots_toFinset,
    ← (IsAlgClosed.splits Q).natDegree_radical_eq_card_roots_toFinset]
  exact le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd hQ
    ((isBigO_eval_sub_exp_mul_eval_iff_X_pow_dvd P Q _).1 h)

end Polynomial

namespace TauCeti

/-- The radicals of `p_km` and `q_km` have degrees `k` and `m`. -/
private theorem natDegree_radical_padeNum_and_padeDen (k m : ℕ) :
    (radical (padeNum k m)).natDegree = k ∧ (radical (padeDen k m)).natDegree = m := by
  have hP := (natDegree_radical_le (a := padeNum k m)).trans_eq (natDegree_padeNum k m)
  have hQ := (natDegree_radical_le (a := padeDen k m)).trans_eq (natDegree_padeDen k m)
  have := le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd
    (P := padeNum k m) (Q := padeDen k m) (n := k + m) (by simp)
    ((natCast_le_analyticOrderAt_iff_X_pow_dvd _ _ _).1
      (le_analyticOrderAt_padeDen_mul_exp_sub_padeNum k m))
  omega

/-- **The zeros of the Padé numerator and denominator of the exponential are simple**: `p_km` and
`q_km` are squarefree. -/
theorem squarefree_expPade (k m : ℕ) :
    Squarefree (padeNum k m) ∧ Squarefree (padeDen k m) := by
  obtain ⟨hP, hQ⟩ := natDegree_radical_padeNum_and_padeDen k m
  have hP0 : padeNum k m ≠ 0 := fun h ↦ by simpa [h] using eval_zero_padeNum k m
  exact ⟨(squarefree_iff_natDegree_radical_eq hP0).2 (by rw [hP, natDegree_padeNum]),
    (squarefree_iff_natDegree_radical_eq (padeDen_ne_zero k m)).2 (by rw [hQ, natDegree_padeDen])⟩

/-- The numerator `p_km` has `k` distinct zeros. -/
@[simp]
theorem card_roots_toFinset_padeNum (k m : ℕ) : (padeNum k m).roots.toFinset.card = k := by
  rw [← (IsAlgClosed.splits _).natDegree_radical_eq_card_roots_toFinset,
    (natDegree_radical_padeNum_and_padeDen k m).1]

/-- The denominator `q_km` has `m` distinct zeros. -/
@[simp]
theorem card_roots_toFinset_padeDen (k m : ℕ) : (padeDen k m).roots.toFinset.card = m := by
  rw [← (IsAlgClosed.splits _).natDegree_radical_eq_card_roots_toFinset,
    (natDegree_radical_padeNum_and_padeDen k m).2]

end TauCeti
