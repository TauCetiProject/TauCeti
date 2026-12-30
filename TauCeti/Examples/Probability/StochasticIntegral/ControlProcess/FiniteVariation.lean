/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation

/-!
# Control processes of a drift, and in discrete time

Let `X_t = t` on `ℝ≥0`, which is its own variation process, and let `B` be the multiplication of
`ℝ`. The process `1 + t` is a control process of `X`. The larger process `2 (2 ∨ t)` is not one, for
every nonzero measure `P`: it is constant on `[0, 2]`, so its Stieltjes measure gives no mass to
`(0, 1)`, while the elementary integral of `1_{(0, 1]}` is `t` at the times `t < 1`. So a process
above a control process need not be a control process, and the comparison of the Stieltjes measures
cannot be removed from `ContinuousLinearMap.IsControlProcess.mono`.

On `ℕ`, every strongly adapted process `X` has the control process
`‖B‖ (1 + ∑_{i < n} ‖X_{i+1} - X_i‖)`, without any assumption on its paths: the sum is the variation
process of `X`, and every process on `ℕ` has finite variation.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace TauCeti.Examples.ControlProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process `1 + t` is a control process of the drift `X_t = t`. -/
theorem isControlProcess_drift (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (ContinuousLinearMap.mul ℝ ℝ).IsControlProcess (fun (t : ℝ≥0) _ ↦ (t : ℝ))
      (fun t _ ↦ 1 + (t : ℝ)) 𝓕 P := by
  have h_mono : Monotone fun t : ℝ≥0 ↦ 1 + (t : ℝ) := NNReal.coe_mono.const_add 1
  have h := Adapted.isControlProcess_of_norm_sub_le (P := P) (𝓕 := 𝓕)
    (X := fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (A := fun t _ ↦ 1 + (t : ℝ))
    (fun _ ↦ measurable_const) (fun _ _ ↦ by positivity) (fun _ ↦ h_mono)
    (fun _ ↦ (by fun_prop : Continuous fun t : ℝ≥0 ↦ 1 + (t : ℝ)).isRightContinuous)
    (ae_of_all _ fun _ s t hst ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), add_sub_add_left_eq_sub])
    (ContinuousLinearMap.mul ℝ ℝ)
  simpa only [ContinuousLinearMap.opNorm_mul, one_mul] using h

/-- For every nonzero measure `P`, the process `2 (2 ∨ t)` is not a control process of the drift
`X_t = t`, although it is above the control process `1 + t`. -/
theorem not_isControlProcess_drift [NeZero P] (𝓕 : Filtration ℝ≥0 mΩ) :
    ¬ (ContinuousLinearMap.mul ℝ ℝ).IsControlProcess (fun (t : ℝ≥0) _ ↦ (t : ℝ))
      (fun t _ ↦ 2 * max 2 (t : ℝ)) 𝓕 P := by
  intro h
  -- the simple process `1_{(0, 1]}`, whose elementary integral is `t` at the times `t ≤ 1`
  let V : SimpleProcess ℝ 𝓕 := .ofFamily {()} (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ ↦ zero_le) (fun _ _ ↦ stronglyMeasurable_const) ⟨1, by simp⟩
  have hV (ω : Ω) : V.integral (ContinuousLinearMap.mul ℝ ℝ) (fun t _ ↦ (t : ℝ)) (1 / 2) ω =
      1 / 2 := by
    rw [SimpleProcess.integral_ofFamily_apply]
    norm_num
  have h_le := h.lintegral_iSup_le V (isStoppingTime_const 𝓕 1)
  have h_zero : P.controlNormSq (fun (t : ℝ≥0) _ ↦ 2 * max 2 (t : ℝ))
      (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) V = 0 := by
    have h_mass : stieltjesMeasureOfMono (fun t : ℝ≥0 ↦ 2 * max 2 (t : ℝ))
        {s | ⊥ < s ∧ (s : WithTop ℝ≥0) < (1 : ℝ≥0)} = 0 := by
      refine le_antisymm ((stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le _ _).trans ?_) zero_le
      refine iSup₂_le fun t ht ↦ ?_
      have ht' : (t : ℝ) ≤ 2 := by
        have : (t : ℝ) < 1 := NNReal.coe_lt_one.2 (WithTop.coe_lt_coe.1 ht)
        linarith
      simp [max_eq_left ht']
    simp only [Measure.controlNormSq_def, Measure.restrict_eq_zero.2 h_mass, lintegral_zero_measure,
      mul_zero, lintegral_zero]
  have h_pos : 0 < ∫⁻ _ : Ω, ‖(1 / 2 : ℝ)‖ₑ ^ 2 ∂P := by
    rw [lintegral_const]
    exact ENNReal.mul_pos (pow_ne_zero 2 (eNorm_ne_zero.2 (by norm_num)))
      (Measure.measure_univ_ne_zero.2 (NeZero.ne P))
  refine (h_pos.trans_le ((lintegral_mono fun ω ↦ ?_).trans (h_le.trans_eq h_zero))).false
  refine le_iSup₂_of_le (1 / 2) (WithTop.coe_lt_coe.2 one_half_lt_one) ?_
  rw [hV]

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On `ℕ`, every strongly adapted process `X` has the control process
`‖B‖ (1 + ∑_{i < n} ‖X_{i+1} - X_i‖)`. -/
theorem isControlProcess_nat {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} (hX : StronglyAdapted 𝓕 X)
    (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    B.IsControlProcess X
      (fun n ω ↦ ‖B‖ * (1 + ∑ i ∈ Finset.range n, ‖X (i + 1) ω - X i ω‖)) 𝓕 P := by
  have h (n : ℕ) (ω : Ω) :
      variationProcess X ⊥ n ω = ∑ i ∈ Finset.range n, ‖X (i + 1) ω - X i ω‖ := by
    rw [variationProcess_of_le bot_le, eVariationOn.Icc_eq_sum_edist_succ,
      ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _, Nat.bot_eq_zero, ← Finset.range_eq_Ico]
    simp only [← dist_edist, dist_eq_norm, Order.succ_eq_add_one]
  simpa only [h] using
    (hasFiniteVariation_of_locallyFiniteOrder X).isControlProcess_one_add hX B P

end TauCeti.Examples.ControlProcess
