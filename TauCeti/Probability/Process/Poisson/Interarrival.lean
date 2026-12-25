/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.CountingPath
public import TauCeti.Probability.Process.Poisson.JumpTimes
import TauCeti.Probability.Distributions.Exponential.PartialSums
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.PointProcess.OccurrenceTime.HittingTime
import TauCeti.Probability.PointProcess.Poisson.Interarrival

/-!
# Interarrival times of filtered Poisson processes

For a natural-valued filtered Poisson process with almost surely right-continuous paths,
the waits between successive levels, starting with the wait from time zero to the first
arrival, are independent exponentials at positive rate. We identify all these waits at
once with the gaps of the path's counting measure and use
`IsPoissonRandomMeasure.hasLaw_toReal_occurrenceGap_infinitePi`. At rate zero the positive
levels are almost surely never reached, so the real-valued product law excludes that case.
The finite-dimensional density follows from the exponential spacings via
`ProbabilityTheory.iIndepFun.hasLaw_succ_withDensity_of_sub_expMeasure`.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition,
  Chapter I, §3.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Chapter 7, Theorem 7.2.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- The random counting measure of an almost surely right-continuous filtered Poisson
process is a Poisson random measure with intensity `α` times Lebesgue measure, including
at rate zero. -/
theorem isPoissonRandomMeasure_countingPathMeasure
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ countingPathMeasure (M · ω)) ((α : ℝ≥0∞) • nnvolume) :=
  (isPoissonRandomMeasure_countingPathMeasure_smul_nnvolume_iff h.measurable_eval_nat
    (h.ae_monotone_of_isRightContinuous hrc) hrc).mpr
    ⟨h.eval_zero_ae_eq_zero.mono fun _ hω ↦ Nat.cast_eq_zero.mp hω,
      h.hasIndepIncrements_nat, fun s t _ ↦ h.hasLaw_sub_nat s t⟩

private theorem ae_occurrenceGap_eq_sub
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) (n : ℕ) :
    (fun ω ↦ ((countingPathMeasure (M · ω)).occurrenceGap n).toReal) =ᵐ[P]
      fun ω ↦ ((Function.hittingAfter (M · ω) (Ici (n + 1)) 0).untopA : ℝ) -
        ((Function.hittingAfter (M · ω) (Ici n) 0).untopA : ℝ) := by
  filter_upwards [hrc, h.hittingAfter_Ici_ae_ne_top hα (n + 1)] with ω hω hfin
  exact hω.toReal_occurrenceGap_countingPathMeasure n hfin

/-- The entire sequence of successive waiting times, including the first, has the product
law of exponentials of rate `α`. The time to reach level zero is zero. -/
theorem hasLaw_untopA_hittingAfter_Ici_sub_infinitePi
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) :
    HasLaw (fun ω (n : ℕ) ↦ ((Function.hittingAfter (M · ω) (Ici (n + 1)) 0).untopA : ℝ) -
      ((Function.hittingAfter (M · ω) (Ici n) 0).untopA : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure α) P := by
  refine ((h.isPoissonRandomMeasure_countingPathMeasure hrc).hasLaw_toReal_occurrenceGap_infinitePi
    hα).congr ?_
  filter_upwards [ae_all_iff.mpr (h.ae_occurrenceGap_eq_sub hrc hα)] with ω hω
  exact (funext hω).symm

/-- The waits from level `n` to level `n + 1` are mutually independent. At rate zero
this concerns only the totalized differences, which are almost surely constant. -/
theorem iIndepFun_untopA_hittingAfter_Ici_sub
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) :
    iIndepFun (fun (n : ℕ) ω ↦ ((Function.hittingAfter (M · ω) (Ici (n + 1)) 0).untopA : ℝ) -
      ((Function.hittingAfter (M · ω) (Ici n) 0).untopA : ℝ)) P := by
  have := h.isProbabilityMeasure
  rcases eq_zero_or_pos α with rfl | hα
  · refine iIndepFun_of_ae_eq_const_outside_subsingleton (subsingleton_singleton (a := 0)) ?_
    intro n hn
    refine ⟨0, ?_⟩
    filter_upwards [h.hittingAfter_Ici_ae_eq_top hrc (Nat.succ_ne_zero n),
      h.hittingAfter_Ici_ae_eq_top hrc (c := n) hn] with ω h₁ h₂
    rw [h₁, h₂, sub_self]
  exact (h.isPoissonRandomMeasure_countingPathMeasure hrc).iIndepFun_toReal_occurrenceGap.congr
    (h.ae_occurrenceGap_eq_sub hrc hα)

/-- The wait from level `n` to level `n + 1` is exponential with rate `α`. -/
theorem hasLaw_untopA_hittingAfter_Ici_sub_expMeasure
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) (n : ℕ) :
    HasLaw (fun ω ↦ ((Function.hittingAfter (M · ω) (Ici (n + 1)) 0).untopA : ℝ) -
      ((Function.hittingAfter (M · ω) (Ici n) 0).untopA : ℝ)) (expMeasure α) P :=
  ((h.isPoissonRandomMeasure_countingPathMeasure hrc).hasLaw_toReal_occurrenceGap hα n).congr
    (h.ae_occurrenceGap_eq_sub hrc hα n).symm

/-- The joint law of the first `k + 1` arrival times has Lebesgue density
`α^(k+1) exp(-α yₖ)` on `0 < y₀ < ⋯ < yₖ`, and zero elsewhere. Every time in
the tuple is almost surely finite by `hittingAfter_Ici_ae_ne_top`. -/
theorem hasLaw_untopA_hittingAfter_Ici_withDensity
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) (k : ℕ) :
    HasLaw (fun ω (i : Fin (k + 1)) ↦
      ((Function.hittingAfter (M · ω) (Ici (i.val + 1)) 0).untopA : ℝ))
      (volume.withDensity ({y : Fin (k + 1) → ℝ | (∀ i, 0 < y i) ∧ StrictMono y}.indicator
        fun y ↦ (α : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (exp (-(α * y (Fin.last k)))))) P := by
  let V (i : Fin (k + 2)) (ω : Ω) : ℝ :=
    (Function.hittingAfter (M · ω) (Ici i.val) 0).untopA
  have hzero : V 0 =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards with ω
    simp only [V, Fin.val_zero, Function.hittingAfter_eq_start (f := (M · ω))
      (mem_Ici.mpr (Nat.zero_le (M 0 ω))),
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, NNReal.coe_zero]
  have hind := (h.iIndepFun_untopA_hittingAfter_Ici_sub hrc).precomp
    (Fin.val_injective (n := k + 1))
  simpa only [V, Fin.val_succ, sub_zero, ENNReal.ofReal_coe_nnreal] using
    iIndepFun.hasLaw_succ_withDensity_of_sub_expMeasure (V := V) (r := α) hind
      (fun i ↦ h.hasLaw_untopA_hittingAfter_Ici_sub_expMeasure hrc hα i.val) hzero

end TauCeti.Probability.IsFilteredPoissonProcess
