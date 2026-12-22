/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.Algebra.Polynomial.LinearFactor.LocalRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.LinearFactor.Basic

/-!
# Checks for products of linear factors over a local ring

Over the dual numbers `ℚ[ε]`, the roots `ε` and `2 + 3ε` reduce to the distinct residues `0` and
`2`, and their polynomial is `X² - (2 + 4ε) X + 2ε`. Any factorization of this polynomial into
linear factors whose roots reduce to `0` and `2` has exactly the roots `ε` and `2 + 3ε`, in that
order.

Both hypotheses of the matching theorem are needed. Over `ℚ[ε]`, the residually equal roots
`ε` and `-ε` give `(X - ε) (X + ε) = X · X`, so without distinct residues the roots are not
determined. Over the nonlocal ring `ℚ × ℚ`, the roots `(0, 0)` and `(1, 1)` differ by a unit,
yet `(X - (0, 0)) (X - (1, 1)) = (X - (0, 1)) (X - (1, 0))`.
-/

public section

namespace TauCeti.Examples.DualNumberRootMatching

open Polynomial DualNumber IsLocalRing

/-- The roots `ε` and `2 + 3ε` have sum `2 + 4ε` and product `2ε`. -/
theorem X_sub_C_eps_mul_X_sub_C_two_add_three_mul_eps :
    (X - C (ε : ℚ[ε])) * (X - C (2 + 3 * ε)) = X ^ 2 - C (2 + 4 * ε) * X + C (2 * ε) := by
  have h : (ε : ℚ[ε]) * (2 + 3 * ε) = 2 * ε := by
    rw [mul_add, mul_left_comm, eps_mul_eps, mul_zero, add_zero, mul_comm]
  rw [X_sub_C_mul_X_sub_C, h, show (ε : ℚ[ε]) + (2 + 3 * ε) = 2 + 4 * ε by ring]

/-- The root `ε` reduces to `0`. -/
theorem residue_eps : residue ℚ[ε] ε = 0 :=
  (residue_eq_zero_iff _).2 (by
    rw [maximalIdeal_eq_span_singleton_eps]
    exact Ideal.mem_span_singleton_self _)

/-- The root `2 + 3ε` reduces to `2`. -/
theorem residue_two_add_three_mul_eps : residue ℚ[ε] (2 + 3 * ε) = 2 := by
  rw [map_add, map_mul, residue_eps, mul_zero, add_zero, map_ofNat]

/-- The residues `0` and `2` of the two roots differ. -/
theorem residue_two_ne_zero : (2 : ResidueField ℚ[ε]) ≠ 0 := by
  rw [← map_ofNat (residue ℚ[ε]), residue_ne_zero_iff_isUnit,
    ← map_ofNat (algebraMap ℚ ℚ[ε])]
  exact (isUnit_iff_ne_zero.2 two_ne_zero).map _

-- Any factorization of `X² - (2 + 4ε) X + 2ε` with roots reducing to `0` and `2` has the roots
-- `ε` and `2 + 3ε`, matched by their residues.
example {b₁ b₂ : ℚ[ε]}
    (h : (X - C b₁) * (X - C b₂) = X ^ 2 - C (2 + 4 * ε) * X + C (2 * ε))
    (h₁ : residue ℚ[ε] b₁ = 0) (h₂ : residue ℚ[ε] b₂ = 2) : b₁ = ε ∧ b₂ = 2 + 3 * ε := by
  have ha : Function.Injective (residue ℚ[ε] ∘ ![ε, 2 + 3 * ε]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [residue_eps, residue_two_add_three_mul_eps, residue_two_ne_zero,
        residue_two_ne_zero.symm]
  have hprod : ∏ i, (X - C (![ε, 2 + 3 * ε] i)) = ∏ i, (X - C (![b₁, b₂] i)) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h, X_sub_C_eps_mul_X_sub_C_two_add_three_mul_eps]
  have hmatch := eq_comp_of_prod_X_sub_C_eq ha hprod (τ := id) fun i ↦ by
    fin_cases i <;> simp [h₁, h₂, residue_eps, residue_two_add_three_mul_eps]
  exact ⟨congrFun hmatch 0, congrFun hmatch 1⟩

-- Without distinct residues the roots are not determined: `(X - ε) (X + ε) = X · X`.
example : ∃ s t : Multiset ℚ[ε],
    (s.map fun a ↦ X - C a).prod = (t.map fun a ↦ X - C a).prod ∧ s ≠ t := by
  refine ⟨{ε, -ε}, {0, 0}, ?_, fun hst ↦ ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [X_sub_C_mul_X_sub_C, X_sub_C_mul_X_sub_C, mul_neg, eps_mul_eps]
    simp
  · have h := congrArg (fun m ↦ (ε : ℚ[ε]) ∈ m) hst
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, true_or,
      or_self, eq_iff_iff, true_iff] at h
    simpa using congrArg TrivSqZeroExt.snd h

-- Over the nonlocal ring `ℚ × ℚ`, a unit difference of the roots does not suffice.
example : (X - C ((0, 0) : ℚ × ℚ)) * (X - C (1, 1)) = (X - C (0, 1)) * (X - C (1, 0)) ∧
    IsUnit (((0, 0) : ℚ × ℚ) - (1, 1)) ∧
    ({(0, 0), (1, 1)} : Multiset (ℚ × ℚ)) ≠ {(0, 1), (1, 0)} := by
  refine ⟨?_, by simp [Prod.isUnit_iff], fun h ↦ ?_⟩
  · rw [X_sub_C_mul_X_sub_C_eq_iff]
    constructor <;> ext <;> norm_num
  · have h' := congrArg (fun m ↦ ((0, 1) : ℚ × ℚ) ∈ m) h
    simp at h'

end TauCeti.Examples.DualNumberRootMatching
