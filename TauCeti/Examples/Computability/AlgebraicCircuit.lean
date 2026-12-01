/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases
import TauCeti.Computability.AlgebraicCircuit.Valiant

/-!
# Checks for arithmetic circuits and Valiant's classes

Inputs count as gates: over `ℤ`, the square `X v ^ 2` is computed with two gates (the input and
its square) and not with one, since a circuit with one gate computes a variable or a constant.
The squaring chain computes `X v ^ 2 ^ k` with `k + 1` gates, attaining the degree bound.

The family with one variable whose every member is that variable is in `VP` with the constant
bound `1`, hence in `VNP`. The family with `2 ^ n` variables and every member `0` is in neither:
its number of variables outgrows every polynomial bound, although `0` is computed with one gate,
and a witness of `VNP` has at least as many variables.

With no kept variables and one summed variable `y`, the subset sum of `y` is `0 + 1 = 1` and that
of the constant `1` is `2`; a sum over the signs `±1` would instead give `0` for `y`.
-/

noncomputable section

open MvPolynomial

namespace TauCeti.AlgebraicCircuitChecks

/-- *circuit_test_square*: over `ℤ`, `X v ^ 2` is computed with two gates. -/
example {V : Type*} (v : V) : Computes (X v ^ 2 : MvPolynomial V ℤ) 2 := by
  refine computes_iff_exists_seq.mpr ⟨fun k ↦ X v ^ (k + 1), fun k hk ↦ ?_, 1, by omega, rfl⟩
  interval_cases k
  · exact Or.inl ⟨v, by simp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, 0, by omega, by ring⟩))

/-- *circuit_test_inputs_count*: over `ℤ`, `X v ^ 2` is not computed with one gate. -/
example {V : Type*} (v : V) : ¬ Computes (X v ^ 2 : MvPolynomial V ℤ) 1 := by
  rw [computes_one_iff, isProjEntry_iff]
  rintro (⟨w, h⟩ | ⟨a, h⟩) <;> have h := congrArg totalDegree h
  · rw [totalDegree_X_pow, totalDegree_X] at h
    omega
  · rw [totalDegree_X_pow, totalDegree_C] at h
    omega

/-- *circuit_test_squaring_chain*: the squaring chain `X v, X v ^ 2, X v ^ 4, …` computes
`X v ^ 2 ^ k` with `k + 1` gates, so the degree bound `2 ^ (s - 1)` of `Computes.totalDegree_le`
is attained. -/
example {V : Type*} (v : V) (k : ℕ) : Computes (X v ^ 2 ^ k : MvPolynomial V ℤ) (k + 1) := by
  refine computes_iff_exists_seq.mpr ⟨fun j ↦ X v ^ 2 ^ j, fun j hj ↦ ?_, k, by omega, rfl⟩
  rcases j with _ | j
  · exact Or.inl ⟨v, by simp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, j, by omega, by simp [pow_succ, pow_mul]⟩))

/-- *vp_test_variable*: the family with one variable whose every member is that variable is in
`VP` with the constant bound `1`, hence in `VNP`. -/
example : (⟨fun _ ↦ 1, fun _ ↦ X 0⟩ : PolyFamily ℤ) ∈ VP ℤ ∧
    (⟨fun _ ↦ 1, fun _ ↦ X 0⟩ : PolyFamily ℤ) ∈ VNP ℤ := by
  have h : (⟨fun _ ↦ 1, fun _ ↦ X 0⟩ : PolyFamily ℤ) ∈ VP ℤ :=
    mem_VP_iff.mpr ⟨1, fun _ ↦ ⟨by simp, by simp, by simpa using computes_X (R := ℤ) (0 : Fin 1)⟩⟩
  exact ⟨h, VP_subset_VNP h⟩

/-- *vp_test_too_many_variables*: the family with `2 ^ n` variables and every member `0` is in
neither `VP` nor `VNP`, since `2 ^ n` exceeds every polynomial bound at some `n`. -/
example : (⟨fun n ↦ 2 ^ n, fun _ ↦ 0⟩ : PolyFamily ℤ) ∉ VP ℤ ∧
    (⟨fun n ↦ 2 ^ n, fun _ ↦ 0⟩ : PolyFamily ℤ) ∉ VNP ℤ := by
  -- Every polynomial `p` with natural coefficients is exceeded by `2 ^ n` at some `n`: for
  -- `n ≥ 1`, `p.eval n ≤ p.eval 1 * n ^ p.natDegree`, and `n ^ d / 2 ^ n` tends to `0`.
  have hlt (p : Polynomial ℕ) : ∃ n, p.eval n < 2 ^ n := by
    have hc : (0 : ℝ) < 1 / (p.eval 1 + 1) := by positivity
    obtain ⟨n, hn, h1⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt p.natDegree
      one_lt_two).eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨n, lt_of_le_of_lt (b := p.eval 1 * n ^ p.natDegree) ?_ ?_⟩
    · simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul]
      gcongr with i hi
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
      have key : (p.eval 1 + 1) * n ^ p.natDegree < 2 ^ n := by
        rw [mul_comm]
        exact_mod_cast hn
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt key
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := mem_VP_iff.mp hf
    obtain ⟨n, hn⟩ := hlt p
    exact hn.not_ge (hp n).1
  · intro hf
    obtain ⟨g, hgVP, hg⟩ := mem_VNP_iff.mp hf
    obtain ⟨p, hp⟩ := mem_VP_iff.mp hgVP
    obtain ⟨n, hn⟩ := hlt p
    obtain ⟨r, hr, -⟩ := hg n
    have := (hp n).1
    simp only at hr
    omega

/-- *subsetSum_test_variable*: with no kept variables, the subset sum of one variable `y` is `1`. -/
example : subsetSum (X 0 : MvPolynomial (Fin (0 + 1)) ℤ) = 1 := by
  rw [subsetSum_apply, ← Finset.powerset_univ, Finset.univ_unique,
    show ({default} : Finset (Fin 1)) = insert 0 ∅ from rfl, Finset.sum_powerset_insert (by simp)]
  have h (w : Fin 1 → MvPolynomial (Fin 0) ℤ) : Fin.append X w 0 = w 0 := Fin.append_right X w 0
  simp [h, Finset.filter_singleton]

/-- *subsetSum_test_constant*: the subset sum of the constant `1` over one variable is `2`. -/
example : subsetSum (C 1 : MvPolynomial (Fin (0 + 1)) ℤ) = 2 := by
  rw [map_one, subsetSum_one, pow_one]

end TauCeti.AlgebraicCircuitChecks
