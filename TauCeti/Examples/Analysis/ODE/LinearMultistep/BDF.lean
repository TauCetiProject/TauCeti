/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.BDF.RootCondition
import Mathlib.NumberTheory.Harmonic.Int
import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
import TauCeti.Analysis.ODE.LinearMultistep.RootCondition

/-!
# Examples: backward differentiation formulas

* The coefficients of the three-step formula are `(-1/3, 3/2, -3, 11/6)`. After division by `11/6`
  this is `(-2/11, 9/11, -18/11, 1)`, as in Table 3 of the lecture notes of Süli.
* For the two-step formula the order condition with `q = 3` fails by `-2`.
* The formulas with `1 ≤ k ≤ 6` steps are zero-stable.
* The formulas with `7` and `8` steps violate the root condition, so the bound `k ≤ 6` in
  `TauCeti.bdf_rootCondition_of_le_six` is sharp. If all roots of `ρ` were in the closed unit disc,
  then `|w| ^ k |ρ(1 / conj w)| ≤ |ρ(w)|` for `|w| ≥ 1`
  (`Polynomial.norm_pow_natDegree_mul_norm_eval_inv_conj_le`). This fails for `k = 7` at
  `w = 1/7 + i`, and for `k = 8` at `w = 4i/3`, which are close to the roots of `ρ` of modulus
  `1.022` and `1.184`.

## References

* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, Section 4.2 and Table 3.
-/

public section

open Polynomial ComplexConjugate

namespace TauCeti.Examples.BDF

open TauCeti.LinearMultistepMethod

/-- The coefficients of the three-step backward differentiation formula. -/
theorem bdf_three : bdf 3 = ⟨![-1 / 3, 3 / 2, -3, 11 / 6], ![0, 0, 0, 1]⟩ := by
  refine LinearMultistepMethod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · have h : (bdf 3).rho = C (11 / 6) * X ^ 3 - C 3 * X ^ 2 + C (3 / 2) * X - C (1 / 3) := by
      refine Polynomial.funext fun x ↦ ?_
      rw [rho_bdf, show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp
      ring
    rw [← coeff_rho, h]
    fin_cases j <;> norm_num [coeff_X, coeff_C]
  · fin_cases j <;> simp

/-- For the two-step formula the two sides of the order condition with `q = 3` differ by `-2`. -/
example : ∑ j : Fin 3, (bdf 2).α j * ((j : ℕ) : ℝ) ^ 3 -
    3 * ∑ j : Fin 3, (bdf 2).β j * ((j : ℕ) : ℝ) ^ 2 = -2 := by
  simp [bdf_two, Fin.sum_univ_three]
  norm_num

/-- The backward differentiation formulas with at most six steps are zero-stable. -/
example {k : ℕ} (hk : 0 < k) (hk6 : k ≤ 6) : (bdf k).IsZeroStable :=
  (bdf_rootCondition_of_le_six hk hk6).isZeroStable

/-- A criterion for a root of `ρ` outside the closed unit disc. -/
theorem not_rootCondition_bdf {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : 1 ≤ ‖w‖)
    (h : ‖aeval w (bdf k).rho‖ ^ 2 < (‖w‖ ^ 2) ^ k * ‖aeval (conj w)⁻¹ (bdf k).rho‖ ^ 2) :
    ¬(bdf k).RootCondition := by
  intro hroot
  have hα : (bdf k).α (Fin.last k) ≠ 0 := by
    rw [bdf_α_last]
    exact_mod_cast (harmonic_pos hk.ne').ne'
  have hle := norm_pow_natDegree_mul_norm_eval_inv_conj_le
    (P := (bdf k).rho.map (algebraMap ℝ ℂ)) (fun z hz ↦ hroot.norm_le_one (by
      rw [← eval_map_algebraMap]
      exact (mem_roots'.1 hz).2)) hw
  rw [natDegree_map, natDegree_rho_of_ne_zero _ hα, eval_map_algebraMap, eval_map_algebraMap] at hle
  refine h.not_ge ?_
  rw [← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hle 2

/-- The seven-step backward differentiation formula violates the root condition. -/
theorem not_rootCondition_bdf_seven : ¬(bdf 7).RootCondition := by
  have hinv : (conj (⟨1 / 7, 1⟩ : ℂ))⁻¹ = ⟨7 / 50, 49 / 50⟩ := by
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext <;> norm_num
  have h1 : aeval (⟨1 / 7, 1⟩ : ℂ) (bdf 7).rho = ⟨-1133612 / 17294403, -159394 / 352947⟩ := by
    rw [rho_bdf, show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  have h2 : aeval (⟨7 / 50, 49 / 50⟩ : ℂ) (bdf 7).rho =
      ⟨-2198953175803 / 13671875000000, -2445696025759 / 5859375000000⟩ := by
    rw [rho_bdf, show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  refine not_rootCondition_bdf (w := ⟨1 / 7, 1⟩) (by norm_num) ?_ ?_
  · rw [← one_le_sq_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  · rw [hinv, h1, h2]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num

/-- The eight-step backward differentiation formula violates the root condition. -/
theorem not_rootCondition_bdf_eight : ¬(bdf 8).RootCondition := by
  have hinv : (conj (⟨0, 4 / 3⟩ : ℂ))⁻¹ = ⟨0, 3 / 4⟩ := by
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext <;> norm_num
  have h1 : aeval (⟨0, 4 / 3⟩ : ℂ) (bdf 8).rho = ⟨-8038909 / 1837080, 481888 / 76545⟩ := by
    rw [rho_bdf, show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  have h2 : aeval (⟨0, 3 / 4⟩ : ℂ) (bdf 8).rho = ⟨15001241 / 18350080, 36273 / 71680⟩ := by
    rw [rho_bdf, show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  refine not_rootCondition_bdf (w := ⟨0, 4 / 3⟩) (by norm_num) ?_ ?_
  · rw [← one_le_sq_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  · rw [hinv, h1, h2]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num

end TauCeti.Examples.BDF
