/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SingleJump
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import TauCeti.Algebra.Order.Group.Indicator

/-!
# The control process of a single jump

Let `X` be the deterministic process `x 1_{[r, ∞)}`, with a single jump of height `x` at a time
`r > ⊥`, that is `MeasureTheory.singleJump` at the constant time `r`. Its elementary integral is
`(V ●[B] X)_t = 1_{r ≤ t} B (V_r) x`, and the process `A = ‖B‖ ‖x‖ 1_{[r, ∞)}` is a control process
of `X` (`ContinuousLinearMap.IsControlProcess`), for every filtration and measure.

The Stieltjes measure of the path of `A` is `‖B‖ ‖x‖` times the Dirac mass at `r`. If `r < τ`, both
`A_{τ-}` and the mass of `(⊥, τ)` are `‖B‖ ‖x‖`, and the control inequality is the bound
`‖B (V_r) x‖² ≤ (‖B‖ ‖x‖)² ‖V_r‖²`. If `τ ≤ r`, both sides vanish.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti.Examples.ControlProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ}

omit [OrderBot ι] in
/-- The path of a process with a single jump at the deterministic time `r` is the step function
`ξ ω 1_{[r, ∞)}`. -/
theorem singleJump_coe_apply {H : Type*} [Zero H] (r : ι) (ξ : Ω → H) (t : ι) (ω : Ω) :
    singleJump (fun _ ↦ (r : WithTop ι)) ξ t ω = (Ici r).indicator (fun _ ↦ ξ ω) t := by
  classical
  simp [singleJump_apply, indicator_apply]

/-- The elementary integral against a single jump of height `x` at a time `r > ⊥` is a single jump
at `r`, of height `B (V r) x`. -/
theorem integral_singleJump (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G) {r : ι} (hr : ⊥ < r)
    (x : F) (t : ι) (ω : Ω) :
    (V ●[B] singleJump (fun _ ↦ (r : WithTop ι)) fun _ ↦ x) t ω =
      singleJump (fun _ ↦ (r : WithTop ι)) (fun ω ↦ B (V r ω) x) t ω := by
  simp only [SimpleProcess.integral_apply, V.apply_of_ne_bot hr.ne', singleJump_coe_apply]
  by_cases ht : r ≤ t
  · rw [indicator_of_mem (mem_Ici.2 ht), map_sum, sum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp12 := V.le_of_mem_support_value p hp
    rcases lt_or_ge p.1 r with h1 | h1
    · rcases le_or_gt r p.2 with h2 | h2
      · simp [h1, h2, ht, h1.not_ge]
      · simp [h1.not_ge, h2.not_ge]
    · simp [h1, h1.trans hp12, h1.not_gt, ht]
  · simp [ht]

variable [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {P : Measure Ω}

/-- Let `X` have a single jump, of height `x`, at a time `r > ⊥`. The process with a single jump at
`r`, of height `‖B‖ * ‖x‖`, is a control process of `X`. -/
theorem isControlProcess_singleJump (x : F) {r : ι} (hr : ⊥ < r) (B : E →L[ℝ] F →L[ℝ] G) :
    B.IsControlProcess (singleJump (fun _ ↦ (r : WithTop ι)) fun _ ↦ x)
      (singleJump (fun _ ↦ (r : WithTop ι)) fun _ ↦ ‖B‖ * ‖x‖) 𝓕 P where
  adapted t := by
    simpa only [funext (singleJump_coe_apply r _ t)] using measurable_const
  nonneg t ω := by
    rw [singleJump_coe_apply]
    exact indicator_nonneg (fun _ _ ↦ by positivity) t
  monotone ω := by
    simpa only [singleJump_coe_apply] using
      (IsUpperSet.Ici r).monotone_indicator monotoneOn_const fun _ _ ↦ by positivity
  isRightContinuous ω := (isCadlag_singleJump _ _ ω).isRightContinuous
  lintegral_iSup_le V τ _ := by
    rw [Measure.controlNormSq_def]
    refine lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
    rw [integral_singleJump V B hr, singleJump_coe_apply]
    by_cases hrt : r ≤ t
    swap
    · simp [hrt]
    have hrτ : (r : WithTop ι) < τ ω := (WithTop.coe_le_coe.2 hrt).trans_lt ht
    have h_meas : stieltjesMeasureOfMono
        (singleJump (fun _ ↦ (r : WithTop ι)) (fun _ : Ω ↦ ‖B‖ * ‖x‖) · ω) =
        ENNReal.ofReal (‖B‖ * ‖x‖) • Measure.dirac r := by
      simp only [singleJump_coe_apply]
      exact stieltjesMeasureOfMono_indicator_Ici (fun h ↦ (h ⊥).not_gt hr) (by positivity)
    have h_mem : r ∈ {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} := ⟨hr, hrτ⟩
    calc ‖(Ici r).indicator (fun _ ↦ B (V r ω) x) t‖ₑ ^ 2
        ≤ (ENNReal.ofReal (‖B‖ * ‖x‖) * ‖V r ω‖ₑ) ^ 2 := by
          rw [indicator_of_mem (mem_Ici.2 hrt), ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact (B.le_opNorm₂ _ _).trans_eq (by ring)
      _ = ENNReal.ofReal (‖B‖ * ‖x‖) * (ENNReal.ofReal (‖B‖ * ‖x‖) * ‖V r ω‖ₑ ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul' (le_trans (by simp) (le_leftValue hrτ)) ?_
          rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
          gcongr
          classical
          rw [setLIntegral_dirac, ite_eq_left h_mem]

end TauCeti.Examples.ControlProcess
