/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.InnerProductSpace.Covector

/-!
# Pointwise pullback of covector fields

`TauCeti.pullbackForm` precomposes each alternating slot with the Fréchet derivative.
Comparison with the operator norm gives a bound in the Gram norm.
-/

public section

noncomputable section

open Module

namespace TauCeti

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise pullback of a covector field by the Fréchet derivative. For Lipschitz maps,
only the almost-everywhere values of this formula will matter. -/
def pullbackForm (f : E → F) (u : F → Covector F k) (x : E) : Covector E k :=
  Covector.toCovector ((u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x))

theorem pullbackForm_apply (f : E → F) (u : F → Covector F k) (x : E) :
    pullbackForm f u x =
      Covector.toCovector ((u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x)) :=
  (rfl)

@[simp]
theorem ofCovector_pullbackForm (f : E → F) (u : F → Covector F k) (x : E) :
    (pullbackForm f u x).ofCovector =
      (u (f x)).ofCovector.compContinuousLinearMap (fderiv ℝ f x) :=
  Covector.ofCovector_toCovector _

@[simp]
theorem pullbackForm_id (u : E → Covector E k) : pullbackForm id u = u := by
  ext x v
  simp

@[simp]
theorem pullbackForm_zero (f : E → F) : pullbackForm f (0 : F → Covector F k) = 0 := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_add (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u + v) = pullbackForm f u + pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_sub (f : E → F) (u v : F → Covector F k) :
    pullbackForm f (u - v) = pullbackForm f u - pullbackForm f v := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

@[simp]
theorem pullbackForm_smul (f : E → F) (c : ℝ) (u : F → Covector F k) :
    pullbackForm f (c • u) = c • pullbackForm f u := by
  ext x
  simp [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {k : ℕ}

/-- A pointwise estimate in the Gram norm via comparison with the operator norm. -/
theorem norm_pullbackForm_le {x : E} {L : ℝ} (h : ‖fderiv ℝ f x‖ ≤ L) (u : F → Covector F k) :
    ‖pullbackForm f u x‖ ≤ √((finrank ℝ E).choose k) * L ^ k * ‖u (f x)‖ := by
  refine (Covector.norm_le_sqrt_choose_mul_norm_ofCovector _).trans ?_
  rw [ofCovector_pullbackForm, mul_assoc, mul_comm (L ^ k)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul (Covector.norm_ofCovector_le _) (pow_le_pow_left₀ (norm_nonneg _) h _)
    (by positivity) (norm_nonneg _)

end TauCeti
