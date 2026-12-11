/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma

/-!
# Elliptic functions constructed from Weierstrass zeta

Positive-order derivatives of the Weierstrass zeta function are elliptic. A finite linear
combination of translates of zeta and its derivatives is elliptic when the coefficients of the
undifferentiated terms sum to zero. These combinations supply the functions used to match
prescribed principal parts in Hermite's decomposition.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.52, pp. 449–450.
* D. F. Lawden, *Elliptic Functions and Applications*, §8.11, pp. 230–231.
-/

public section

open scoped BigOperators

namespace PeriodPair

variable (L : PeriodPair)

/-- Every positive-order derivative of Weierstrass zeta is elliptic for the same lattice. -/
theorem isEllipticFunction_iteratedDeriv_succ_weierstrassZeta (n : ℕ) :
    L.IsEllipticFunction (iteratedDeriv (n + 1) L.weierstrassZeta) := by
  induction n with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    refine ⟨L.meromorphic_weierstrassZeta.deriv, fun l hl z ↦ ?_⟩
    have h := funext (L.weierstrassZeta_add_coe · (⟨l, hl⟩ : L.lattice))
    rw [← deriv_comp_add_const, h, deriv_add_const]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- A constant plus a finite linear combination of translates of Weierstrass zeta and its
derivatives is elliptic when the coefficients of the undifferentiated terms sum to zero. -/
theorem isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta (C : ℂ)
    (s : Finset ℂ) (n : ℕ) (c : ℂ → ℕ → ℂ) (hres : 0 < n → ∑ u ∈ s, c u 0 = 0) :
    L.IsEllipticFunction fun z ↦
      C + ∑ u ∈ s, ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
  cases n with
  | zero => simpa using IsEllipticFunction.const L C
  | succ n =>
    refine ⟨(Meromorphic.const C).fun_add (Meromorphic.fun_sum fun u _ ↦ ?_), fun l hl z ↦ ?_⟩
    · simp only [Finset.sum_range_succ', iteratedDeriv_zero]
      refine (Meromorphic.fun_sum fun j _ ↦ (Meromorphic.const (c u (j + 1))).fun_mul ?_).fun_add
        ((Meromorphic.const (c u 0)).fun_mul ?_)
      · exact Meromorphic.meromorphic_fun_comp_sub_const_iff_meromorphic.mpr
          (L.isEllipticFunction_iteratedDeriv_succ_weierstrassZeta j).meromorphic
      · exact Meromorphic.meromorphic_fun_comp_sub_const_iff_meromorphic.mpr
          L.meromorphic_weierstrassZeta
    · have hderiv (u : ℂ) (j : ℕ) :
          iteratedDeriv (j + 1) L.weierstrassZeta (z + l - u) =
            iteratedDeriv (j + 1) L.weierstrassZeta (z - u) := by
        rw [add_sub_right_comm]
        exact (L.isEllipticFunction_iteratedDeriv_succ_weierstrassZeta j).periodic l hl (z - u)
      have hzeta (u : ℂ) : L.weierstrassZeta (z + l - u) =
          L.weierstrassZeta (z - u) + L.quasiPeriod ⟨l, hl⟩ := by
        rw [add_sub_right_comm]
        exact L.weierstrassZeta_add_coe (z - u) ⟨l, hl⟩
      have hshift (u : ℂ) :
          (∑ j ∈ Finset.range (n + 1), c u j * iteratedDeriv j L.weierstrassZeta (z + l - u)) =
            (∑ j ∈ Finset.range (n + 1), c u j * iteratedDeriv j L.weierstrassZeta (z - u)) +
              c u 0 * L.quasiPeriod ⟨l, hl⟩ := by
        simp only [Finset.sum_range_succ', iteratedDeriv_zero, hderiv, hzeta, mul_add, add_assoc]
      simp only [hshift, Finset.sum_add_distrib, ← Finset.sum_mul, hres (Nat.zero_lt_succ n),
        zero_mul, add_zero]

end PeriodPair
