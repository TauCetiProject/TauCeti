/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Weighted strong integrals of bounded operator families

An essentially bounded operator family with integrable weighted vector orbits integrates
scalar L¹ weights vectorwise. The construction requires neither a group action
nor measurability in the operator norm. The input and output spaces may differ.
The total Bochner convention makes the construction zero on an incomplete
codomain; its Banach-space consumers use the ordinary vector integral.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] {μ : Measure X}

/-- An operator-family bound controls every weighted vector integral. -/
theorem norm_integral_smul_apply_le_of_opNorm_le (K : X → E →L[𝕜] F)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) {f : X → 𝕜} (hf : Integrable (fun x => ‖f x‖) μ) (v : E) :
    ‖∫ x, f x • K x v ∂μ‖ ≤ C * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
  calc
    ‖∫ x, f x • K x v ∂μ‖ ≤ ∫ x, ‖f x‖ * (C * ‖v‖) ∂μ := by
      refine norm_integral_le_of_norm_le (hf.mul_const _) ?_
      filter_upwards [hC] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((K x).le_of_opNorm_le hx v) (norm_nonneg _)
    _ = C * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
      rw [integral_mul_const, ← mul_assoc, mul_comm (∫ x, ‖f x‖ ∂μ) C]

variable (K : X → E →L[𝕜] F)

/-- Integrate a bounded operator family with integrable weighted vector orbits. -/
def weightedStrongIntegralL1 (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖K x‖ ≤ C) :
    (X →₁[μ] 𝕜) →L[𝕜] E →L[𝕜] F :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (f : X →₁[μ] 𝕜) v => ∫ x, f x • K x v ∂μ)
      (fun f₁ f₂ v => by
        rw [← integral_add (hint f₁ v) (hint f₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, add_smul])
      (fun c f v => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f v w => by
        rw [← integral_add (hint f v) (hint f w)]
        simp_rw [map_add, smul_add])
      (fun c f v => by
        rw [← integral_smul]
        simp_rw [map_smul, smul_comm c]))
    hbdd.choose fun f v => by
      simpa [L1.norm_eq_integral_norm] using
        norm_integral_smul_apply_le_of_opNorm_le K hbdd.choose_spec (L1.integrable_coeFn f).norm v

/-- The weighted strong integral retains the actual vectorwise integral formula. -/
@[simp]
theorem weightedStrongIntegralL1_apply (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖K x‖ ≤ C)
    (f : X →₁[μ] 𝕜) (v : E) :
    weightedStrongIntegralL1 K μ hint hbdd f v = ∫ x, f x • K x v ∂μ := by
  rw [weightedStrongIntegralL1]
  rfl

/-- The strong integral of the class of an integrable scalar function. -/
@[simp]
theorem weightedStrongIntegralL1_toL1 (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖K x‖ ≤ C) {f : X → 𝕜}
    (hf : Integrable f μ) (v : E) :
    weightedStrongIntegralL1 K μ hint hbdd (hf.toL1 f) v = ∫ x, f x • K x v ∂μ := by
  rw [weightedStrongIntegralL1_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- The total Bochner integral vanishes on an incomplete codomain. -/
theorem weightedStrongIntegralL1_of_not_completeSpace (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖K x‖ ≤ C) (hF : ¬CompleteSpace F)
    (f : X →₁[μ] 𝕜) : weightedStrongIntegralL1 K μ hint hbdd f = 0 := by
  ext v
  simp only [weightedStrongIntegralL1_apply, integral_of_not_completeSpace hF,
    zero_apply]

/-- Any operator-family bound controls the norm of each weighted strong integral. -/
theorem norm_weightedStrongIntegralL1_le (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖K x‖ ≤ C)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) (f : X →₁[μ] 𝕜) :
    ‖weightedStrongIntegralL1 K μ hint hbdd f‖ ≤ C * ‖f‖ := by
  by_cases hμ : μ = 0
  · subst μ
    have hf : f = 0 := by
      apply Lp.ext
      rw [ae_zero]
      exact Filter.eventually_bot
    simp [hf]
  · let := ae_neBot.mpr hμ
    obtain ⟨x, hx⟩ := hC.exists
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hx
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg f)) fun v => ?_
    simpa [weightedStrongIntegralL1_apply, L1.norm_eq_integral_norm] using
      norm_integral_smul_apply_le_of_opNorm_le K hC (L1.integrable_coeFn f).norm v

end TauCeti
