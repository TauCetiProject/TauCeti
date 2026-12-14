/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-!
# The Sobolev energy form against test functions

The principal energy form against a scalar test function is the integral pairing of its
classical gradient with the conormal gradient of the Sobolev function.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions Gradient

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- The principal energy form against a test function is its conormal-gradient integral. -/
theorem energyFormH1_test_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p μ Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        (W1p.gradient u x) ∂μ := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

end TauCeti.PDE
