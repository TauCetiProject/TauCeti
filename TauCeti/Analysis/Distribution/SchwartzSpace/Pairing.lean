/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Pairing Schwartz functions with functions of polynomial growth

The bound `SchwartzMap.exists_one_add_norm_sq_rpow_mul_norm_le` gives absolute convergence
of the pairing with a function integrable after division by a power of `1 + ‖x‖²`.
This needs no growth condition on the underlying measure.
-/

public section

open MeasureTheory
open scoped SchwartzMap

/-- A Schwartz function times a function integrable with weight `(1 + ‖x‖²)⁻ᵏ` is integrable. -/
theorem SchwartzMap.integrable_smul_of_integrable_weighted {E F 𝕜 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    {μ : Measure E} {g : E → F} {k : ℕ}
    (φ : 𝓢(E, 𝕜)) (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    Integrable (fun x ↦ φ x • g x) μ := by
  obtain ⟨C, hC⟩ := φ.exists_one_add_norm_sq_rpow_mul_norm_le (2 * k)
  have h := hg.bdd_smul (φ := fun x ↦ (1 + ‖x‖ ^ 2) ^ k • φ x) C
    (by fun_prop) (.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast] using hC x)
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply', smul_assoc]
  rw [smul_comm (φ x), smul_inv_smul₀ (by positivity)]
