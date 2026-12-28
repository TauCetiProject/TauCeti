/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.IdentDistrib.Conditional
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.Reflection
import TauCeti.Probability.Process.Stopping

/-!
# The reflection principle for Brownian motion at a stopping time

Let `W` be a Brownian motion relative to a filtration and `τ` a stopping time. The path that follows
`W` up to `τ` and the negatives of its increments afterwards is again a Brownian motion. On an event
of the past of `τ` it has the same law as `W`.

At the first time a Brownian motion reaches a level `a ≥ 0`, the reflected path at time `t` is
`2 * a - B t` if the level is reached by time `t`. This gives the joint law of the value at time `t`
and the event that the level is reached by time `t`. The reflection principle for one level and its
consequences for the running maximum are in `TauCeti.Probability.BrownianMotion.Reflection`.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianReal.identDistrib_two_mul_stoppedProcess_sub`: if
  almost every path is right continuous, then on an event of the past of the stopping time the
  reflected path has the law of the path.
* `TauCeti.Probability.IsFilteredPreBrownianReal.isBrownianReal_two_mul_stoppedProcess_sub`: if
  almost every path is continuous, the reflected process is a Brownian motion.
* `ProbabilityTheory.IsBrownianReal.measure_exists_le_ge_inter_preimage`: for `0 ≤ a`, on the event
  that the level `a` is reached by time `t`, the values `B t` and `2 * a - B t` have the same law.
* `ProbabilityTheory.IsBrownianReal.measure_exists_le_ge_and_le`: for `0 ≤ a` and `b ≤ a`, the
  probability that the level `a` is reached by time `t` and `B t ≤ b` is the probability that
  `B t` is at least `2 * a - b`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §2.6, §2.8.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {A : Set Ω}

/-- **Reflection principle on an event of the past.** Let `W` be a pre-Brownian motion relative to
`ℱ` with almost surely right-continuous paths, `τ` a stopping time and `A` an event of the past of
`τ`. Under the restriction of `P` to `A`, the path of `W` reflected at `τ` has the law of the path
of `W`. -/
theorem identDistrib_two_mul_stoppedProcess_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    IdentDistrib (fun ω t ↦ 2 * stoppedProcess W τ t ω - W t ω) (fun ω t ↦ W t ω)
      (P.restrict A) (P.restrict A) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- The increments after `s` and their negatives are both Brownian.
  have hsymm (s : ℝ≥0) : IdentDistrib (fun ω t ↦ W s ω - W (s + t) ω)
      (fun ω t ↦ W (s + t) ω - W s ω) P P := by
    have hm := (hW.hasLaw_shift s).aemeasurable
    have hn : AEMeasurable (fun ω t ↦ W s ω - W (s + t) ω) P := by
      simpa only [Pi.neg_def, neg_sub] using hm.neg
    refine (identDistrib_iff_forall_finset_identDistrib hn hm).2 fun I ↦ ?_
    have h := hW.toIsPreBrownianReal.shift s
    simpa only [Pi.neg_apply, neg_sub] using (h.neg.hasLaw I).identDistrib (h.hasLaw I)
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
    hτ.identDistrib_two_nsmul_stoppedProcess_sub hW.adapted hrc hsymm hW.indep_shift hA

/-- The reflection at a stopping time of a pre-Brownian motion relative to `ℱ` with almost surely
right-continuous paths is a pre-Brownian motion. -/
theorem isPreBrownianReal_two_mul_stoppedProcess_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω)) (hτ : IsStoppingTime ℱ τ) :
    IsPreBrownianReal (fun t ω ↦ 2 * stoppedProcess W τ t ω - W t ω) P where
  hasLaw I := by
    have h := (condIdentDistrib_iff.2 fun _ hA ↦
      hW.identDistrib_two_mul_stoppedProcess_sub hrc hτ hA).identDistrib
    exact (h.comp (Finset.measurable_restrict I)).symm.hasLaw (hW.hasLaw I)

/-- **Reflection principle at a stopping time.** The reflection at a stopping time of a Brownian
motion relative to `ℱ` is a Brownian motion. -/
theorem isBrownianReal_two_mul_stoppedProcess_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ) :
    IsBrownianReal (fun t ω ↦ 2 * stoppedProcess W τ t ω - W t ω) P where
  toIsPreBrownianReal := hW.isPreBrownianReal_two_mul_stoppedProcess_sub
    (hc.mono fun _ h ↦ h.isRightContinuous) hτ
  cont := hc.mono fun _ h ↦ (continuous_const.mul h.stoppedProcess).sub h

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {a b : ℝ}

/-- **Reflection principle for the value at time `t`.** On the event that a Brownian motion reaches
the level `a ≥ 0` by time `t`, its value `B t` lies in a measurable set `S` with the same
probability as the reflected value `2 * a - B t`. -/
theorem measure_exists_le_ge_inter_preimage (hB : IsBrownianReal B P) (t : ℝ≥0) (ha : 0 ≤ a)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P ({ω | ∃ s ≤ t, a ≤ B s ω} ∩ B t ⁻¹' S) =
      P ({ω | ∃ s ≤ t, a ≤ B s ω} ∩ (fun ω ↦ 2 * a - B t ω) ⁻¹' S) := by
  obtain ⟨W, hWm, hWc, hW0, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  have hF := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hWm
  let τ (ω : Ω) : WithTop ℝ≥0 := Function.hittingAfter (W · ω) (Ici a) 0
  have hτ : IsStoppingTime (Filtration.natural W hWm) τ :=
    hF.adapted.isStoppingTime_hittingAfter_of_isClosed hWc isClosed_Ici 0
  let A : Set Ω := {ω | ∃ s ≤ t, a ≤ W s ω}
  have hAτ : A = {ω | τ ω ≤ t} := by
    ext ω
    refine .trans ?_ (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (hWc ω).isRightContinuous).symm
    simp [A]
  have hA : MeasurableSet[hτ.measurableSpace] A := hAτ ▸ IsStoppingTime.measurableSet_le' hτ t
  -- On `A` the process stopped at the hitting time has the value `a` at time `t`.
  have hstop {ω : Ω} (hω : ω ∈ A) : stoppedProcess W τ t ω = a := by
    have hle : τ ω ≤ t := by rwa [hAτ] at hω
    rw [stoppedProcess_eq_of_ge hle]
    exact (hWc ω).stoppedValue_hittingAfter_Ici_eq ((hW0 ω).trans_le ha)
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have h := ((TauCeti.condIdentDistrib_iff.2 fun _ hC ↦
    hF.identDistrib_two_mul_stoppedProcess_sub (.of_forall fun ω ↦ (hWc ω).isRightContinuous)
      hτ hC).comp (measurable_pi_apply t)).measure_inter_preimage_eq hτ.measurableSpace_le hA hS
  have hEq : EqOn (fun ω ↦ 2 * stoppedProcess W τ t ω - W t ω) (fun ω ↦ 2 * a - W t ω) A :=
    fun ω hω ↦ by simp only [hstop hω]
  have hWS : P (A ∩ W t ⁻¹' S) = P (A ∩ (fun ω ↦ 2 * a - W t ω) ⁻¹' S) :=
    h.symm.trans (congrArg P (hEq.inter_preimage_eq S))
  have hae := hWB.symm.ae_eq
  exact (measure_congr (hae.preimage ({f | ∃ s ≤ t, a ≤ f s} ∩ {f | f t ∈ S}))).trans <|
    hWS.trans (measure_congr (hae.preimage ({f | ∃ s ≤ t, a ≤ f s} ∩ {f | 2 * a - f t ∈ S}))).symm

/-- **Joint law of the running maximum and the value at time `t`.** For `0 ≤ a` and `b ≤ a`, the
probability that a Brownian motion reaches the level `a` by time `t` and has a value at most `b` at
time `t` is the probability that its value at time `t` is at least `2 * a - b`. -/
theorem measure_exists_le_ge_and_le (hB : IsBrownianReal B P) (t : ℝ≥0) (ha : 0 ≤ a)
    (hb : b ≤ a) :
    P {ω | (∃ s ≤ t, a ≤ B s ω) ∧ B t ω ≤ b} = P {ω | 2 * a - b ≤ B t ω} := by
  refine (hB.measure_exists_le_ge_inter_preimage t ha measurableSet_Iic).trans (congrArg P ?_)
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨⟨t, le_rfl, by linarith⟩, by linarith⟩⟩

end ProbabilityTheory.IsBrownianReal
