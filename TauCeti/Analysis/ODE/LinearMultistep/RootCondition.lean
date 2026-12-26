/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.ZeroStability
public import TauCeti.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
import TauCeti.Analysis.Polynomial.PowerRemainder

/-!
# The root criterion for zero-stability

A linear multistep method is zero-stable exactly when its first characteristic polynomial
satisfies the root condition. This criterion lets one check stability from the coefficients
alone, without finding a basis of solutions of the homogeneous recurrence.

The coefficients of the remainder of `X ^ n` modulo `ρ` express the value at index `n`
in terms of the starting values. Under the root condition,
`Polynomial.Splits.exists_l1Norm_X_pow_mod_le` bounds these coefficients independently of
`n`. The argument uses the actual degree of `ρ`, which may be less than the step count.

`RootCondition.norm_pow_natDegree_mul_norm_aeval_rho_inv_conj_le` is a necessary condition at a
single point outside the unit disc, by which one can disprove the root condition without computing
roots.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes,
  University of Oxford, 2022, Section 3.3, Theorem 6.
-/

public section

open Finset Polynomial
open scoped ComplexConjugate

namespace TauCeti.LinearMultistepMethod

variable {k : ℕ} {m : LinearMultistepMethod k}

/-- For a solution of the homogeneous recurrence with nonzero characteristic polynomial,
the coefficients of `X ^ n % ρ` give the weights of the starting values at step `n`. -/
theorem eq_sum_coeff_X_pow_mod_rho_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hρ : m.rho ≠ 0) {y : ℕ → E} (hy : ∀ n, ∑ j : Fin (k + 1), m.α j • y (n + j) = 0)
    (n : ℕ) : y n = ∑ i ∈ range k, (X ^ n % m.rho).coeff i • y i := by
  -- Pair a polynomial with the sequence by sending each monomial X^i to y i.
  let F : ℝ[X] →ₗ[ℝ] E := lsum fun i ↦ LinearMap.toSpanSingleton ℝ E (y i)
  have hX (i : ℕ) : F (X ^ i) = y i := by
    rw [← monomial_one_right_eq_X_pow]
    simp [F]
  have hshift (i : ℕ) : F (X ^ i * m.rho) = 0 := by
    rw [rho_eq_sum_monomial, Finset.mul_sum, map_sum, ← hy i]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [X_pow_mul_monomial, F, add_comm]
  have hmul (q : ℝ[X]) : F (q * m.rho) = 0 := by
    rw [q.as_sum_support_C_mul_X_pow, Finset.sum_mul, map_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, hshift, smul_zero]
  have hs : (X ^ n % m.rho).support ⊆ range k := by
    intro i hi
    rw [mem_range, ← WithBot.coe_lt_coe]
    exact ((le_degree_of_mem_supp i hi).trans_lt (degree_mod_lt _ hρ)).trans_le
      (natDegree_le_iff_degree_le.mp m.natDegree_rho_le)
  calc
    y n = F (X ^ n % m.rho) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm m.rho, map_sub, hmul, sub_zero, hX]
    _ = _ := by
      rw [Polynomial.lsum_apply, Polynomial.sum_eq_of_subset _ (by simp) hs]
      simp

/-- **The root condition implies zero-stability.** A uniform bound for the coefficient
lengths of the remainders of powers of `X` is a zero-stability constant. -/
theorem RootCondition.isZeroStable (h : m.RootCondition) : m.IsZeroStable := by
  have hs := IsAlgClosed.splits (m.rho.map (algebraMap ℝ ℂ))
  obtain ⟨K, hK⟩ := hs.exists_l1Norm_X_pow_mod_le fun z hz ↦
    (m.rootCondition_iff.mp h) z (by rwa [IsRoot.def, eval_map_algebraMap] at hz)
  refine m.isZeroStable_iff.mpr ⟨K, m.isZeroStableWith_iff.mpr fun y hy n ↦ ?_⟩
  have hb : (X ^ n % m.rho).l1Norm ≤ K := by
    rw [← l1Norm_map _ (algebraMap ℝ ℂ) (fun x ↦ Complex.norm_real x),
      map_mod, Polynomial.map_pow, map_X]
    exact hK n
  have hsol : ∀ i, ∑ j : Fin (k + 1), m.α j • y (i + j) = 0 := hy
  rw [eq_sum_coeff_X_pow_mod_rho_smul h.rho_ne_zero hsol n, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [smul_eq_mul, abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((norm_coeff_le_l1Norm _ i).trans hb) (abs_nonneg _)

variable (m)

/-- A linear multistep method satisfies the root condition if and only if it is
zero-stable, even when the newest state coefficient vanishes. -/
theorem rootCondition_iff_isZeroStable : m.RootCondition ↔ m.IsZeroStable :=
  ⟨RootCondition.isZeroStable, IsZeroStable.rootCondition⟩

-- The two-step presentation of y (n + 1) = y n has a vanishing newest coefficient.
example (β : Fin 3 → ℝ) : (⟨![-1, 1, 0], β⟩ : LinearMultistepMethod 2).IsZeroStable := by
  let u : LinearMultistepMethod 2 := ⟨![-1, 1, 0], β⟩
  have hρ : u.rho = X - 1 := by
    simp [rho_eq_sum_monomial, u, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
    ring
  apply u.rootCondition_iff_isZeroStable.mp
  refine u.rootCondition_iff.mpr fun z hz ↦ ?_
  have hz1 : z = 1 := by simpa [hρ, sub_eq_zero] using hz
  subst z
  refine ⟨norm_one.le, fun _ ↦ ?_⟩
  simpa [hρ] using (rootMultiplicity_X_sub_C_self (x := (1 : ℂ)))

variable {m} in
/-- **A necessary condition for the root condition.** If `m` satisfies the root condition, then
`‖w‖ ^ n * ‖ρ((conj w)⁻¹)‖ ≤ ‖ρ(w)‖` for `1 ≤ ‖w‖`, where `n` is the degree of `ρ`. One point `w`
at which this fails shows that the root condition is violated. -/
theorem RootCondition.norm_pow_natDegree_mul_norm_aeval_rho_inv_conj_le (h : m.RootCondition)
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖w‖ ^ m.rho.natDegree * ‖aeval (conj w)⁻¹ m.rho‖ ≤ ‖aeval w m.rho‖ := by
  have hle := norm_pow_natDegree_mul_norm_eval_inv_conj_le
    (P := m.rho.map (algebraMap ℝ ℂ)) (fun z hz ↦ h.norm_le_one (by
      rw [← eval_map_algebraMap]
      exact (mem_roots'.1 hz).2)) hw
  rwa [natDegree_map, eval_map_algebraMap, eval_map_algebraMap] at hle

end TauCeti.LinearMultistepMethod
