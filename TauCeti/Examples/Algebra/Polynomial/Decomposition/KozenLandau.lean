/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.AdicDigit
public import TauCeti.Algebra.Polynomial.Decomposition.KozenLandau
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Examples: decomposing polynomials

This file runs the Kozen–Landau procedure `Polynomial.kozenLandau` on small polynomials, through its
correctness theorem, and shows what its hypotheses exclude.

* Over `𝔽₅`, the polynomial `X⁶ + X⁵ + 2X⁴ + 3X³ + 3X² + X + 1` decomposes with outer degree `2` and
  with outer degree `3`.
* Over `ℚ` the procedure decomposes `X⁶ + 4X⁴ + 4X² + 1`, and it reports that `X⁴ + X` and the
  nonmonic polynomial `2X⁴ + 2X²` have no normal decomposition with outer degree `2`.
* With outer degree `1` it returns the trivial decomposition: it does not test indecomposability.
* Over `𝔽₂`, the polynomial `X⁴ + X²` has two normal decompositions with outer degree `2`, so the
  outer degree has to be a unit in the uniqueness theorem.
* The digits of `X³` with respect to `X²` are not all constant, and those of `X²` with respect to
  `X - 1` are `1`, `2` and `1`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 20.3 (v), p. 581.
-/

public section

open Polynomial

namespace TauCeti.Examples

/-- Over `𝔽₅`, `X⁶ + X⁵ + 2X⁴ + 3X³ + 3X² + X + 1 = (X² + 4X + 1) ∘ (X³ + 3X² + 4X)`. -/
example : kozenLandau (X ^ 6 + X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + X + 1 : (ZMod 5)[X]) 2 =
    some (X ^ 2 + 4 * X + 1, X ^ 3 + 3 * X ^ 2 + 4 * X) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  rw [kozenLandau_eq_some_iff (.of_mul_eq_one 3 (by decide))]
  refine ⟨by monicity!, by monicity!, by compute_degree!, by simp, ?_⟩
  simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
  linear_combination -(X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 3 * X) * h5

/-- Over `𝔽₅`, `X⁶ + X⁵ + 2X⁴ + 3X³ + 3X² + X + 1 = (X³ + 3X + 1) ∘ (X² + 2X)`. -/
example : kozenLandau (X ^ 6 + X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + X + 1 : (ZMod 5)[X]) 3 =
    some (X ^ 3 + 3 * X + 1, X ^ 2 + 2 * X) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  rw [kozenLandau_eq_some_iff (.of_mul_eq_one 2 (by decide))]
  refine ⟨by monicity!, by monicity!, by compute_degree!, by simp, ?_⟩
  simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
  linear_combination -(X ^ 5 + 2 * X ^ 4 + X ^ 3 + X) * h5

/-- Over `ℚ`, `X⁶ + 4X⁴ + 4X² + 1 = (X² + 1) ∘ (X³ + 2X)`. -/
example : kozenLandau (X ^ 6 + 4 * X ^ 4 + 4 * X ^ 2 + 1 : ℚ[X]) 2 =
    some (X ^ 2 + 1, X ^ 3 + 2 * X) := by
  rw [kozenLandau_eq_some_iff (IsUnit.mk0 _ (by norm_num))]
  refine ⟨by monicity!, by monicity!, by compute_degree!, by simp, ?_⟩
  simp only [add_comp, pow_comp, X_comp, one_comp]
  ring

/-- With outer degree `1` the procedure returns the trivial decomposition `X ∘ (X³ + X)`. -/
example : kozenLandau (X ^ 3 + X : ℚ[X]) 1 = some (X, X ^ 3 + X) := by
  rw [kozenLandau_eq_some_iff (by simp)]
  exact ⟨monic_X, by monicity!, natDegree_X, by simp, X_comp.symm⟩

/-- The nonmonic polynomial `2X⁴ + 2X²` has no normal decomposition. -/
example : kozenLandau (2 * X ^ 4 + 2 * X ^ 2 : ℚ[X]) 2 = none := by
  rw [kozenLandau_eq_none_iff (IsUnit.mk0 _ (by norm_num))]
  intro g h H
  have hdeg : (2 * X ^ 4 + 2 * X ^ 2 : ℚ[X]).natDegree = 4 := by compute_degree!
  have := H.monic.coeff_natDegree
  rw [hdeg] at this
  norm_num [coeff_X_pow, coeff_ofNat_mul] at this

/-- `X⁴ + X` has no normal decomposition with outer degree `2` over `ℚ`: the coefficient of `X³`
in `(X² + cX + d) ∘ (X² + bX)` is `2b` and that of `X` is `bc`. -/
example : kozenLandau (X ^ 4 + X : ℚ[X]) 2 = none := by
  rw [kozenLandau_eq_none_iff (IsUnit.mk0 _ (by norm_num))]
  intro g h H
  have hdeg : (X ^ 4 + X : ℚ[X]).natDegree = 4 := by compute_degree!
  have hh : h.natDegree = 2 := by have := H.natDegree_eq; omega
  have hh2 := H.monic_right.coeff_natDegree
  have hg2 := H.monic_left.coeff_natDegree
  have hf := H.eq_comp
  rw [hh] at hh2
  rw [H.natDegree_left] at hg2
  rw [g.as_sum_range_C_mul_X_pow, h.as_sum_range_C_mul_X_pow, hh, H.natDegree_left] at hf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, H.coeff_zero_right, hh2, hg2, C_0, C_1,
    zero_add, pow_zero, pow_one, one_mul, mul_one, add_comp, mul_comp, C_comp, X_comp,
    pow_comp] at hf
  have hexp : (X ^ 4 + X : ℚ[X]) = X ^ 4 + C (2 * h.coeff 1) * X ^ 3 +
      C (h.coeff 1 ^ 2 + g.coeff 1) * X ^ 2 + C (g.coeff 1 * h.coeff 1) * X + C (g.coeff 0) := by
    rw [hf]
    simp only [C_mul, C_add, C_pow, map_ofNat]
    ring
  have h3 := congrArg (fun p : ℚ[X] ↦ p.coeff 3) hexp
  have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hexp
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h1
  norm_num at h3 h1
  simp [h3] at h1

/-- Over `𝔽₂`, `X⁴ + X²` is both `X² ∘ (X² + X)` and `(X² + X) ∘ X²`: normal decompositions with
outer degree `r` need not be unique if `r` is not a unit. -/
example : IsNormalDecomposition (X ^ 4 + X ^ 2 : (ZMod 2)[X]) 2 (X ^ 2) (X ^ 2 + X) ∧
    IsNormalDecomposition (X ^ 4 + X ^ 2 : (ZMod 2)[X]) 2 (X ^ 2 + X) (X ^ 2) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  refine ⟨⟨monic_X_pow 2, by monicity!, natDegree_X_pow 2, by simp, ?_⟩,
    ⟨by monicity!, monic_X_pow 2, by compute_degree!, by simp, ?_⟩⟩
  · rw [pow_comp, X_comp]
    linear_combination -X ^ 3 * h2
  · rw [add_comp, pow_comp, X_comp]
    ring

/-- The digits of `X⁶` with respect to `X³` are the coefficients of `X²`. -/
example (i : ℕ) : adicDigit (X ^ 3) (X ^ 6 : ℚ[X]) i = C ((X ^ 2 : ℚ[X]).coeff i) := by
  rw [← (monic_X_pow 3).adicDigit_comp (by simp), pow_comp, X_comp, ← pow_mul]

/-- The digit of index `1` of `X³` with respect to `X²` is `X`, so `X³` is not a polynomial
in `X²`. -/
example : adicDigit (X ^ 2) (X ^ 3 : ℚ[X]) 1 = X := by
  have hX : (X ^ 3 : ℚ[X]) = ∑ j ∈ Finset.range 2, (if j = 1 then X else 0) * (X ^ 2) ^ j := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, ite_eq_right zero_ne_one, ite_eq_left rfl]
    ring
  rw [hX, (monic_X_pow 2).adicDigit_sum_mul_pow fun j _ ↦ ?_]
  · simp
  · rw [degree_X_pow]
    split_ifs
    · rw [degree_X]
      norm_num
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _

/-- `X² = 1 + 2(X - 1) + (X - 1)²`: the digits of `X²` with respect to `X - 1` are `1`, `2`
and `1`. -/
example : adicDigit (X - 1) (X ^ 2 : ℤ[X]) 0 = 1 ∧ adicDigit (X - 1) (X ^ 2 : ℤ[X]) 1 = 2 ∧
    adicDigit (X - 1) (X ^ 2 : ℤ[X]) 2 = 1 := by
  have hh : (X - 1 : ℤ[X]).Monic := by monicity!
  have hdeg : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hf : (X ^ 2 : ℤ[X]) = (X ^ 2 + 2 * X + 1 : ℤ[X]).comp (X - 1) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
    ring
  rw [hf]
  simp only [hh.adicDigit_comp (hdeg ▸ one_pos)]
  norm_num [coeff_X_pow, coeff_X, coeff_one]

end TauCeti.Examples
