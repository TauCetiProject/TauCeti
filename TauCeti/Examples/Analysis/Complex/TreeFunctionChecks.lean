/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.TreeFunction
public import TauCeti.RingTheory.PowerSeries.TreeFunction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checks for tree functions

* Binary trees, `φ = (1 + u)²`: `τ = 1` and `ρ = 1/4`.
* Cayley trees, `φ = e^u`: `τ = 1`, and `∑ nⁿ⁻¹ zⁿ / n!` has radius of convergence `ρ = e⁻¹`.
* `c₀ ≠ 0` cannot be dropped: for `φ = u` every `τ` satisfies the characteristic equation, and the
  solution `y = 0` has infinite radius of convergence.
-/

public section

open FormalMultilinearSeries PowerSeries

namespace TauCeti

/-! ### Binary trees -/

private theorem choose_two_eq_zero {n : ℕ} (hn : n ∉ Finset.range 3) : Nat.choose 2 n = 0 :=
  Nat.choose_eq_zero_of_lt (by simpa [Nat.succ_le_iff] using hn)

private theorem treeKernel_choose_two :
    treeKernel (fun n ↦ (Nat.choose 2 n : ℝ)) = fun u ↦ (1 + u) ^ 2 := by
  ext u
  rw [treeKernel_def, tsum_eq_sum (s := Finset.range 3) fun n hn ↦ by simp [choose_two_eq_zero hn]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self]
  push_cast
  ring

/-- The generating function of binary trees, the solution of `y = z (1 + y)²`, has radius of
convergence `1/4`. -/
theorem radius_ofScalars_lagrangeSolution_choose_two :
    (ofScalars ℂ fun n ↦
      ((coeff n (lagrangeSolution (mk fun n ↦ (Nat.choose 2 n : ℝ))) : ℝ) : ℂ)).radius =
        ENNReal.ofReal (1 / 4) := by
  have hd : HasDerivAt (fun u : ℂ ↦ (1 + u) ^ 2) 4 1 := by
    convert HasDerivAt.fun_pow ((hasDerivAt_id' (1 : ℂ)).const_add 1) 2 using 1
    norm_num
  have h := radius_ofScalars_lagrangeSolution (c := fun n ↦ (Nat.choose 2 n : ℝ)) (R := 2) (τ := 1)
    (fun n ↦ Nat.cast_nonneg _) (by simp)
    (fun r _ _ ↦ summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ by
      simp [choose_two_eq_zero hn])
    one_pos one_lt_two (by
      rw [treeKernel_choose_two, Complex.ofReal_one, hd.deriv]
      norm_num)
  rw [h, treeKernel_choose_two]
  norm_num

/-! ### Cayley trees -/

private theorem treeKernel_inv_factorial :
    treeKernel (fun n ↦ (n.factorial : ℝ)⁻¹) = Complex.exp := by
  ext u
  rw [treeKernel_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp [div_eq_inv_mul]

private theorem mk_inv_factorial : (mk fun n ↦ (n.factorial : ℝ)⁻¹) = exp ℝ := by
  ext n
  simp [coeff_exp]

/-- The exponential generating function `∑ nⁿ⁻¹ zⁿ / n!` of rooted labelled trees has radius of
convergence `e⁻¹`. -/
theorem radius_ofScalars_treeFunction :
    (ofScalars ℂ fun n ↦ ((coeff n (treeFunction ℝ) : ℝ) : ℂ)).radius =
      ENNReal.ofReal (Real.exp (-1)) := by
  have h := radius_ofScalars_lagrangeSolution (c := fun n ↦ (n.factorial : ℝ)⁻¹) (R := 2) (τ := 1)
    (fun n ↦ by positivity) (by simp)
    (fun r _ _ ↦ (Real.summable_pow_div_factorial r).congr fun n ↦ div_eq_inv_mul _ _)
    one_pos one_lt_two (by simp [treeKernel_inv_factorial])
  rw [mk_inv_factorial, lagrangeSolution_exp, treeKernel_inv_factorial] at h
  rw [h, Complex.exp_ofReal_re, Real.exp_neg, one_div]

/-! ### The hypothesis `c₀ ≠ 0` -/

private theorem treeKernel_single :
    treeKernel (fun n ↦ if n = 1 then 1 else 0) = fun u ↦ u := by
  ext u
  rw [treeKernel_def, tsum_eq_single 1 fun n hn ↦ by simp [hn]]
  simp

example (τ : ℝ) : treeKernel (fun n ↦ if n = 1 then 1 else 0) τ =
    τ * deriv (treeKernel fun n ↦ if n = 1 then 1 else 0) τ := by
  simp [treeKernel_single]

example : lagrangeSolution (mk fun n ↦ if n = 1 then 1 else 0 : ℝ⟦X⟧) = 0 :=
  (eq_lagrangeSolution
    (by rw [subst_zero_of_constantCoeff_zero (by simp), mul_zero])).symm

end TauCeti
