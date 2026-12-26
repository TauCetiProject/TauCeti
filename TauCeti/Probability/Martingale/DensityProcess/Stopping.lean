/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ContinuousStopping

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Bochner
import TauCeti.Probability.Martingale.WithDensity
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.Process.Predictable.StrictPast

/-!
# Stopped martingales under a change of measure

Let `P` and `Q` be finite measures, let `ℱ` be a filtration and let `Z` be a nonnegative adapted
process with right-continuous paths such that `Z t` is a density of `Q` with respect to `P` on the
σ-algebra `ℱ t`, for every `t`. Then the value of `Z` at a bounded stopping time `τ` is a density of
`Q` with respect to `P` on the past of `τ`. It follows that a strongly progressive process `X`
stopped at an arbitrary stopping time is a martingale for `Q` if and only if the process `Z X`,
stopped at the same time, is a martingale for `P`. Here a process is stopped with
`MeasureTheory.stopIndicator`, as in the definition of a local martingale.

The measure `Q` need not be absolutely continuous with respect to `P` on the whole σ-algebra, and
`Z` may vanish. For processes which are not stopped, no regularity of the paths is needed; see
`MeasureTheory.StronglyAdapted.martingale_iff_martingale_smul_of_forall_setLIntegral_eq`.

## Main results

* `MeasureTheory.measure_eq_setLIntegral_stoppedValue_of_forall_setLIntegral_eq`: the density of `Q`
  on the past of a bounded stopping time.
* `MeasureTheory.IsStronglyProgressive.martingale_stopIndicator_iff_of_forall_setLIntegral_eq`: the
  stopped process `X` is a `Q`-martingale if and only if the stopped process `Z X` is a
  `P`-martingale.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter III, §3.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsFiniteMeasure P]
  [IsFiniteMeasure Q] {ℱ : Filtration ι mΩ} {Z : ι → Ω → ℝ} {t : ι} {τ : Ω → WithTop ι}

/-- **The density at a stopping time.** Suppose that `ENNReal.ofReal (Z t)` is a density of `Q` with
respect to `P` on `ℱ t` for every `t`, and that `Z` is adapted with almost surely right-continuous
paths. Then `ENNReal.ofReal` of the value of `Z` at a stopping time `τ ≤ t` is a density of `Q` with
respect to `P` on the past of `τ`. -/
theorem measure_eq_setLIntegral_stoppedValue_of_forall_setLIntegral_eq [Nonempty ι]
    (hZ : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂P, IsRightContinuous (Z · ω))
    (hQ : ∀ t s, MeasurableSet[ℱ t] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂P)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    Q A = ∫⁻ ω in A, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
  -- The positive part of `Z` is a martingale, and gives the same densities.
  let W : ι → Ω → ℝ := fun t ω ↦ max (Z t ω) 0
  have hW (z : ℝ) : ENNReal.ofReal (max z 0) = ENNReal.ofReal z := by simp [ENNReal.ofReal_max]
  have hWc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω) :=
    hZc.mono fun ω h ↦ h.continuous_comp (continuous_id.max continuous_const)
  have hM : Martingale W ℱ P := martingale_of_forall_setLIntegral_eq (ν := Q)
    (fun t ↦ (continuous_id.max continuous_const).comp_stronglyMeasurable (hZ t))
    (fun t ↦ .of_forall fun ω ↦ le_max_right _ _)
    fun t s hs ↦ by simpa only [W, hW] using hQ t s hs
  have hWτ (ω : Ω) : ENNReal.ofReal (stoppedValue Z τ ω) = ENNReal.ofReal (stoppedValue W τ ω) :=
    (hW _).symm
  simp_rw [hWτ, hQ t A (hτ.measurableSpace_le_of_le_const hb A hA), ← hW (Z t _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hM.integrable t).restrict
      (.of_forall fun ω ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable_stoppedValue hWc hτ hb).restrict
      (.of_forall fun ω ↦ le_max_right _ _),
    hM.setIntegral_stoppedValue_eq hWc hτ hb hA]

variable [OrderBot ι] [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : ι → Ω → E}

/-- At a fixed time `t`, the process `X` stopped at `τ` is integrable for `Q` if and only if `Z X`
stopped at `τ` is integrable for `P`, and their integrals over the events of the past of `min t τ`
agree. -/
private theorem integrable_stopIndicator_iff_and_setIntegral_eq
    (hX : IsStronglyProgressive ℱ X) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, IsRightContinuous (Z · ω)) (hZ0 : ∀ t, 0 ≤ᵐ[P] Z t)
    (hQ : ∀ t s, MeasurableSet[ℱ t] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂P)
    (hτ : IsStoppingTime ℱ τ) (t : ι) :
    (Integrable (stopIndicator τ X t) Q ↔
      Integrable (stopIndicator τ (fun t ω ↦ Z t ω • X t ω) t) P) ∧
    ∀ B, MeasurableSet[((isStoppingTime_const ℱ t).min hτ).measurableSpace] B →
      ∫ ω in B, stopIndicator τ X t ω ∂Q =
        ∫ ω in B, stopIndicator τ (fun t ω ↦ Z t ω • X t ω) t ω ∂P := by
  have hσ := (isStoppingTime_const ℱ t).min hτ
  have hY : StronglyMeasurable[hσ.measurableSpace] (stopIndicator τ X t) := by
    rw [stopIndicator_eq_indicator, stoppedProcess_eq_stoppedValue]
    exact (hX.stronglyMeasurable_stoppedValue hσ).indicator
      (hσ.le_measurableSpace_of_const_le (fun ω ↦ bot_le) _ (hτ.measurableSet_gt ⊥))
  have hN : stopIndicator τ (fun t ω ↦ Z t ω • X t ω) t =
      fun ω ↦ stoppedValue Z (fun ω ↦ min (t : WithTop ι) (τ ω)) ω • stopIndicator τ X t ω := by
    ext ω
    simp only [stopIndicator_apply, stoppedValue, smul_ite, smul_zero]
  have hZm := (((hZ.isStronglyProgressive_of_isRightContinuous hZc).stronglyMeasurable_stoppedValue
    hσ).mono hσ.measurableSpace_le).measurable.aemeasurable (μ := P)
  have h0 : 0 ≤ᵐ[P] stoppedValue Z fun ω ↦ min (t : WithTop ι) (τ ω) :=
    (TauCeti.Probability.ae_forall_mem_of_isClosed_of_isRightContinuous isClosed_Ici hZ0
      (.of_forall hZc)).mono fun ω h ↦ h _
  have hd (A : Set Ω) (hA : MeasurableSet[hσ.measurableSpace] A) :=
    measure_eq_setLIntegral_stoppedValue_of_forall_setLIntegral_eq hZ (.of_forall hZc) hQ
      hσ (fun ω ↦ min_le_left _ _) hA
  rw [hN]
  exact ⟨integrable_iff_integrable_smul_of_forall_setLIntegral_eq hσ.measurableSpace_le hZm h0 hd
    hY, fun B ↦ setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq hσ.measurableSpace_le hZm
      h0 hd hY⟩

/-- **Change of measure for stopped martingales.** Suppose that `Z t` is a density of `Q` with
respect to `P` on `ℱ t` for every `t`, and that `Z` is adapted and nonnegative with right-continuous
paths. A strongly progressive process `X` stopped at a stopping time `τ` is a martingale for `Q` if
and only if `Z X` stopped at `τ` is a martingale for `P`. -/
theorem IsStronglyProgressive.martingale_stopIndicator_iff_of_forall_setLIntegral_eq
    [CompleteSpace E] (hX : IsStronglyProgressive ℱ X) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, IsRightContinuous (Z · ω)) (hZ0 : ∀ t, 0 ≤ᵐ[P] Z t)
    (hQ : ∀ t s, MeasurableSet[ℱ t] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂P)
    (hτ : IsStoppingTime ℱ τ) :
    Martingale (stopIndicator τ X) ℱ Q ↔
      Martingale (stopIndicator τ fun t ω ↦ Z t ω • X t ω) ℱ P := by
  have hprog {Y : ι → Ω → E} (hY : IsStronglyProgressive ℱ Y) :=
    (isStable_iff_stopIndicator.mp ℱ.isStable_isStronglyProgressive Y hY τ hτ).stronglyAdapted
  have hZX : IsStronglyProgressive ℱ fun t ω ↦ Z t ω • X t ω := fun t ↦
    (hZ.isStronglyProgressive_of_isRightContinuous hZc t).smul (hX t)
  have key := integrable_stopIndicator_iff_and_setIntegral_eq hX hZ hZc hZ0 hQ hτ
  rw [(hprog hX).martingale_stopIndicator_iff_setIntegral_eq,
    (hprog hZX).martingale_stopIndicator_iff_setIntegral_eq]
  refine and_congr (forall_congr' fun t ↦ (key t).1) <| forall₂_congr fun s t ↦
    forall_congr' fun hst ↦ forall₂_congr fun A hA ↦ ?_
  -- An event of time `s` on which `s < τ` belongs to the past of `min r τ` for `s ≤ r`.
  have hB (r : ι) (hsr : s ≤ r) :
      MeasurableSet[((isStoppingTime_const ℱ r).min hτ).measurableSpace]
        (A ∩ {ω | (s : WithTop ι) < τ ω}) := by
    rw [(isStoppingTime_const ℱ r).measurableSet_min_iff hτ, IsStoppingTime.measurableSpace_const]
    exact ⟨ℱ.mono hsr _ (hA.inter (hτ.measurableSet_gt s)),
      hτ.leftMeasurableSpace_le _ (Filtration.measurableSet_leftMeasurableSpace_inter_const_lt hA)⟩
  rw [(key s).2 _ (hB s le_rfl), (key t).2 _ (hB t hst)]

end MeasureTheory
