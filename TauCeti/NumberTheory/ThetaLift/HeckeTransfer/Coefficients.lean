/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Operator
import TauCeti.Algebra.Polynomial.Module.Division
import TauCeti.Algebra.Polynomial.Module.Eval

/-!
# Coefficient transfer for a Hecke polynomial identity

If two Hecke polynomials differ by a scalar factor with unit constant coefficient,
the weighted source term of index `i ≤ n` is a linear combination of target terms of
index at most `i`. For fixed scalar factor, residue norm, index and target cutoff,
the coefficients are uniform over the family. For lifts, the source operators are
composed before the lift and the target operators after it.

This generalizes
[`New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean#L550)
from lsernau/grh-lean.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace TauCeti

/-- Recover the weighted source term `B x i` using target terms `A x j` with `j ≤ i`.
The coefficients are uniform in `x`. For a family of lifts `L`, take
`A x j = (U j).comp (L x)` and `B x j = (L x).comp (T j)`. -/
theorem exists_sum_heckeOperator_eq_smul {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (A B : ι → ℕ → M)
    {q a : R} {P : R[X]} (hP : IsUnit (P.coeff 0)) {n m i : ℕ} (hin : i ≤ n)
    (h : ∀ x, heckeOperatorPolynomial m q 1 (A x) = P • heckeOperatorPolynomial n q a (B x)) :
    ∃ c : Fin (i + 1) → R, ∀ x, (∑ j, c j • A x j) = (a ^ i * q ^ i.choose 2) • B x i := by
  obtain ⟨u, hu⟩ := hP
  let g := PowerSeries.invOfUnit (P : R⟦X⟧) u
  refine ⟨fun j ↦ if j.val ≤ m then (-1) ^ i * PowerSeries.coeff (i - j.val) g *
    ((-1) ^ j.val * q ^ j.val.choose 2) else 0, fun x ↦ ?_⟩
  have heq := PolynomialModule.coeff_eq_sum_smul_coeff_smul
    (heckeOperatorPolynomial n q a (B x)) P u hu.symm i
  rw [← h x, coeff_heckeOperatorPolynomial, ite_eq_left hin] at heq
  calc
    _ = (-1 : R) ^ i • ∑ j : Fin (i + 1), PowerSeries.coeff (i - j.val) g •
        (heckeOperatorPolynomial m q 1 (A x)).coeff j := by
      rw [Finset.smul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [coeff_heckeOperatorPolynomial]
      by_cases hj : j.val ≤ m <;> simp [hj, mul_smul]
    _ = _ := by
      have hsign : (-1 : R) ^ i * (-a) ^ i = a ^ i := by
        rw [← mul_pow, neg_one_mul, neg_neg]
      rw [← heq, ← mul_smul]
      congr 1
      rw [← mul_assoc, hsign]

/-- A pointwise Hecke polynomial identity implies the same uniform coefficient transfer
when the scalar ring is an infinite domain and the coefficient module is torsion-free. -/
theorem exists_sum_heckeOperator_eq_smul_of_eval {R M ι : Type*} [CommRing R]
    [IsDomain R] [Infinite R] [AddCommMonoid M] [Module R M] [Module.IsTorsionFree R M]
    (A B : ι → ℕ → M) {q a : R} {P : R[X]} (hP : IsUnit (P.coeff 0)) {n m i : ℕ} (hin : i ≤ n)
    (h : ∀ x (z : R),
      (∑ j ∈ range (m + 1), ((-z) ^ j * q ^ j.choose 2) • A x j) =
        P.eval z • ∑ j ∈ range (n + 1), ((-(a * z)) ^ j * q ^ j.choose 2) • B x j) :
    ∃ c : Fin (i + 1) → R, ∀ x, (∑ j, c j • A x j) = (a ^ i * q ^ i.choose 2) • B x i := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  refine exists_sum_heckeOperator_eq_smul A B hP (m := m) hin fun x ↦
    PolynomialModule.funext fun z ↦ ?_
  simpa only [PolynomialModule.eval_smul, eval_heckeOperatorPolynomial, one_mul] using h x z

end TauCeti
