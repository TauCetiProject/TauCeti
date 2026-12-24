/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-!
# Asymptotic bounds in finite dimensions
-/

public section

namespace TauCeti

open Asymptotics Filter

variable {α : Type*} {l : Filter α}

/-- Finitely many coordinatewise exponential bounds can be dominated by one exponential rate.
The sum of the absolute values of the individual rates is a canonical choice that also covers
negative rates and an empty index type. -/
theorem finite_pi_isBigO_exp_of_each {ι : Type*} [Fintype ι]
    (height : α → ℝ) (hheight : ∀ x, 0 ≤ height x)
    {W : Type*} [NormedAddCommGroup W] (F : α → ι → W)
    (hF : ∀ i, ∃ C : ℝ, (fun x ↦ F x i) =O[l] fun x ↦ Real.exp (C * height x)) :
    ∃ C : ℝ, F =O[l] fun x ↦ Real.exp (C * height x) := by
  choose C hC using hF
  let B : ℝ := ∑ i, |C i|
  refine ⟨B, isBigO_pi.mpr fun i ↦ (hC i).trans ?_⟩
  refine isBigO_iff.mpr ⟨1, .of_forall fun x ↦ ?_⟩
  have hiB : C i ≤ B := (le_abs_self (C i)).trans <|
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hiB (hheight x))

/-- Applying a finite-dimensional linear equivalence preserves a bound in big-O form. -/
theorem isBigO_linearEquiv_comp {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : E ≃ₗ[ℂ] Z) {F : α → E} {g : α → ℝ}
    (hF : F =O[l] g) : (fun x ↦ e (F x)) =O[l] g := by
  let ec : E ≃L[ℂ] Z := e.toContinuousLinearEquiv
  exact (ec.isBigO_comp F l).trans hF

end TauCeti
