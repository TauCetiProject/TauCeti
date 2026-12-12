/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation of convolution against Haar measure
-/

public section

namespace MeasureTheory

open Filter
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ}

/-- Dilation of both factors in a bilinear convolution contributes the inverse Haar Jacobian. -/
theorem convolution_comp_dilation {A B F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : A →L[ℝ] B →L[ℝ] F)
    {k k' : E → A} {f g : E → B} (hr : 0 < r) (a c : ℝ)
    (hk : ∀ z, k z = a • k' (r • z)) (hg : g =ᵐ[μ] fun z ↦ c • f (r • z)) (x : E) :
    (k ⋆[L, μ] g) x = (a * c * (r ^ Module.finrank ℝ E)⁻¹) • (k' ⋆[L, μ] f) (r • x) := by
  rw [convolution_congr L (EventuallyEq.refl (ae μ) k) hg, convolution_def, convolution_def]
  simp_rw [hk, L.map_smul₂, map_smul, smul_smul, smul_sub]
  rw [integral_smul]
  have h := Measure.integral_comp_smul_of_nonneg μ
    (fun z ↦ L (k' z) (f (r • x - z))) r (hR := hr.le)
  rw [h, smul_smul]

end MeasureTheory
