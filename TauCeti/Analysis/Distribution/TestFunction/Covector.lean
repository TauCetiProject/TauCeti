/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Exterior derivative of test forms with the Gram norm

Transporting `TestFunction.extDerivCLM` along `TauCeti.Covector.ofCovectorL` puts test forms
and their derivatives in the same coefficient spaces as Sobolev forms. In particular the two
components of a test form's Sobolev jet are both test functions on the original open set,
and extending them to a larger open set commutes with taking the derivative.
-/

public section

noncomputable section

open TauCeti TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω Ω' : Opens V} {k : ℕ}

/-- Exterior differentiation on test forms with the Gram norm on covectors. -/
def covectorExtDerivCLM :
    𝓓(Ω, Covector V k) →L[ℝ] 𝓓(Ω, Covector V (k + 1)) :=
  postcompCLM (Covector.ofCovectorL V (k + 1)).symm.toContinuousLinearMap ∘L
    extDerivCLM ∘L postcompCLM (Covector.ofCovectorL V k).toContinuousLinearMap

/-- The derivative is the classical exterior derivative in alternating-map coordinates. -/
@[simp]
theorem covectorExtDerivCLM_apply (φ : 𝓓(Ω, Covector V k)) (x : V) :
    covectorExtDerivCLM φ x =
      Covector.toCovector (extDeriv (fun y ↦ (φ y).ofCovector) x) := by
  simp [covectorExtDerivCLM, postcompCLM_apply, Function.comp_def]

/-- Exterior differentiation squares to zero on covector-valued test forms. -/
@[simp]
theorem covectorExtDerivCLM_covectorExtDerivCLM (φ : 𝓓(Ω, Covector V k)) :
    covectorExtDerivCLM (covectorExtDerivCLM φ) = 0 := by
  have h := ((Covector.ofCovectorL V k).toContinuousLinearMap.contDiff.comp φ.contDiff)
  ext x : 1
  simp only [covectorExtDerivCLM_apply, Covector.ofCovector_toCovector]
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Covector.ofCovectorL_apply] at h
  rw [extDeriv_extDeriv h (by simp)]
  simp

/-- Exterior differentiation commutes with extension of test forms to a larger open set. -/
@[simp]
theorem covectorExtDerivCLM_monoCLM (φ : 𝓓(Ω, Covector V k)) :
    covectorExtDerivCLM (monoCLM ℝ φ : 𝓓(Ω', Covector V k)) =
      monoCLM ℝ (covectorExtDerivCLM φ) := by
  simp [covectorExtDerivCLM, postcompCLM_monoCLM]

end TestFunction
