/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic

/-!
# The control process of a single jump

Let `X` be the deterministic process `x 1_{[r, ∞)}`, with a single jump of height `x` at a time
`r > ⊥`. Its elementary integral is `(V ●[B] X)_t = 1_{r ≤ t} B (V_r) x`, and the process
`A = ‖B‖ ‖x‖ 1_{[r, ∞)}` is a control process of `X` (`TauCeti.IsControlProcess`): this is a control
process of a process which is not constant, on every index and for every filtration and measure.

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

/-- The deterministic process with a single jump, of height `x`, at time `r`. -/
def singleJump (r : ι) (x : F) (t : ι) (_ : Ω) : F := (Ici r).indicator (fun _ ↦ x) t

/-- The elementary integral against a single jump of height `x` at a time `r > ⊥` is a single jump
at `r`, of height `B (V r) x`. -/
theorem integral_singleJump (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) {r : ι} (hr : ⊥ < r)
    (x : F) (t : ι) (ω : Ω) :
    (V ●[B] singleJump r x) t ω = (Ici r).indicator (fun _ ↦ B (V r ω) x) t := by
  rw [SimpleProcess.integral_apply, V.apply_of_ne_bot hr.ne']
  by_cases ht : r ≤ t
  · rw [indicator_of_mem (mem_Ici.2 ht), map_sum, sum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp12 := V.le_of_mem_support_value p hp
    rcases lt_or_ge p.1 r with h1 | h1
    · rcases le_or_gt r p.2 with h2 | h2
      · simp [singleJump, h1, h2, ht, h1.not_ge]
      · simp [singleJump, h1.not_ge, h2.not_ge]
    · simp [singleJump, h1, h1.trans hp12, h1.not_gt, ht]
  · simp [singleJump, ht]

/-- The deterministic function `c 1_{[r, ∞)}` is nondecreasing for `c ≥ 0`. -/
theorem monotone_indicator_Ici {ι : Type*} [Preorder ι] (r : ι) {c : ℝ} (hc : 0 ≤ c) :
    Monotone ((Ici r).indicator fun _ ↦ c) := by
  intro s t hst
  by_cases hs : r ≤ s
  · simp [hs, hs.trans hst]
  · simpa [hs] using indicator_nonneg (fun _ _ ↦ hc) t

/-- The deterministic function `c 1_{[r, ∞)}` is right-continuous. -/
theorem isRightContinuous_indicator_Ici {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] (r : ι) (c : ℝ) : IsRightContinuous ((Ici r).indicator fun _ ↦ c) := by
  intro t
  rcases lt_or_ge t r with ht | ht
  · refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq ?_
      (indicator_of_notMem (notMem_Ici.2 ht) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
    exact indicator_of_notMem (notMem_Ici.2 hs) _
  · exact continuousWithinAt_const.congr
      (fun s hs ↦ indicator_of_mem (mem_Ici.2 (ht.trans (le_of_lt hs))) _)
      (indicator_of_mem (mem_Ici.2 ht) _)

variable [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {P : Measure Ω}

/-- The Stieltjes measure of the jump function `c 1_{[r, ∞)}` is `c` times the Dirac mass at `r`. -/
theorem stieltjesMeasureOfMono_indicator_Ici {r : ι} (hr : ⊥ < r) {c : ℝ} (hc : 0 ≤ c) :
    stieltjesMeasureOfMono ((Ici r).indicator fun _ ↦ c) =
      ENNReal.ofReal c • Measure.dirac r := by
  refine ((monotone_indicator_Ici r hc).eq_stieltjesMeasureOfMono_of_measure_Ioc
    (isRightContinuous_indicator_Ici r c) (fun a b hab ↦ ?_) ?_).symm
  · rcases lt_or_ge a r with ha | ha
    · rcases le_or_gt r b with hb | hb
      · simp [ha, hb, ha.not_ge]
      · simp [hb.not_ge, ha.not_ge]
    · simp [ha, ha.not_gt, ha.trans hab.le]
  · simp [botSet_eq_singleton_of_isBot isBot_bot, hr.ne']

/-- Let `X` have a single jump, of height `x`, at a time `r > ⊥`. The process with a single jump at
`r`, of height `‖B‖ * ‖x‖`, is a control process of `X`. -/
theorem isControlProcess_singleJump (B : E →L[ℝ] F →L[ℝ] G) {r : ι} (hr : ⊥ < r) (x : F) :
    IsControlProcess B (singleJump r x) (singleJump r (‖B‖ * ‖x‖)) 𝓕 P where
  adapted _ := measurable_const
  nonneg t _ := indicator_nonneg (fun _ _ ↦ by positivity) t
  monotone _ := monotone_indicator_Ici r (by positivity)
  isRightContinuous _ := isRightContinuous_indicator_Ici r _
  lintegral_iSup_le V τ _ := by
    rw [controlNormSq_def]
    refine lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
    rw [integral_singleJump B V hr]
    by_cases hrt : r ≤ t
    swap
    · simp [hrt]
    have hrτ : (r : WithTop ι) < τ ω := (WithTop.coe_le_coe.2 hrt).trans_lt ht
    have h_meas : stieltjesMeasureOfMono (singleJump r (‖B‖ * ‖x‖) · ω) =
        ENNReal.ofReal (‖B‖ * ‖x‖) • Measure.dirac r :=
      stieltjesMeasureOfMono_indicator_Ici hr (by positivity)
    have h_mem : r ∈ {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} := ⟨hr, hrτ⟩
    calc ‖(Ici r).indicator (fun _ ↦ B (V r ω) x) t‖ₑ ^ 2
        ≤ (ENNReal.ofReal (‖B‖ * ‖x‖) * ‖V r ω‖ₑ) ^ 2 := by
          rw [indicator_of_mem (mem_Ici.2 hrt), ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact (B.le_opNorm₂ _ _).trans_eq (by ring)
      _ = ENNReal.ofReal (‖B‖ * ‖x‖) * (ENNReal.ofReal (‖B‖ * ‖x‖) * ‖V r ω‖ₑ ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul' (le_trans (by simp [singleJump]) (le_leftValue hrτ)) ?_
          rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
          gcongr
          classical
          rw [setLIntegral_dirac, ite_eq_left h_mem]

end TauCeti.Examples.ControlProcess
