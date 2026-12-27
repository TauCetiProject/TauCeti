/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.CountableStopping
public import TauCeti.Probability.Process.CountableLevelLocalizer
public import TauCeti.Probability.Process.LocalProperty

/-!
# Bounded localization of continuous local martingales on raw filtrations

On a finite measure space, a native local martingale whose paths are almost surely continuous, with
the same value at a time as at any time it covers, admits a localizing sequence whose native stopped
stages are bounded martingales. The centered stages have bound `n + 1`, and the full stages have
bound `2 * n + 1`, simultaneously at all times outside one common null set. In particular, each
stage has every finite moment.

The time index is any second-countable conditionally complete linear order with a least element and
the order topology. The condition on covering pairs is void on a densely ordered index such as
`ℝ≥0`. In general, together with continuity, it says that the paths are càdlàg without jumps.

These stages evaluate the original process on its original filtration, providing bounded
martingales for subsequent localized constructions. The original process need not be literally
adapted and its initial value need not be integrable. No completeness or right continuity of
the filtration is required.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §5.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory.Locally

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {ℱ : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : ι → Ω → E}

/-- On a finite measure space, a native local martingale whose paths are almost surely continuous,
with the same value at a time as at any time it covers, has bounded native martingale stages on its
original raw filtration, even without adaptation or moments of its initial value. On a densely
ordered index, the condition `hcov` on covering pairs is void. For the native stage
`Z := stopIndicator (ρ n) M`, the
centered bound `‖Z t ω - Z ⊥ ω‖ ≤ n + 1` and full bound `‖Z t ω‖ ≤ 2 * n + 1` hold
simultaneously for all stage indices `n` and times `t`, outside one common null set. -/
theorem exists_isLocalizingSequence_bounded_martingale
    (hM : Locally (fun X ↦ Martingale X ℱ P) ℱ M P)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → M t ω = M s ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ P ∧
      (∀ n, Martingale (stopIndicator (ρ n) M) ℱ P) ∧
      ∀ᵐ ω ∂P, ∀ n t,
        let Z := stopIndicator (ρ n) M
        ‖Z t ω - Z ⊥ ω‖ ≤ (n : ℝ) + 1 ∧ ‖Z t ω‖ ≤ 2 * (n : ℝ) + 1 := by
  -- Use an adapted surrogate only to construct stopping times; retain M in the stopped stages.
  obtain ⟨Y, hY, heq⟩ := hM.exists_stronglyAdapted_ae_eq fun _ h ↦ h.stronglyAdapted
  have hcY : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
    filter_upwards [hc, heq] with ω hω heqω
    simpa only [heqω] using hω
  have hcovY : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → Y t ω = Y s ω := by
    filter_upwards [hcov, heq] with ω hω heqω
    simpa only [heqω] using hω
  obtain ⟨χ, hχ, hχcount, hbound⟩ :=
    hY.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le hcY hcovY
  refine ⟨min hM.localSeq χ, hM.isLocalizingSequence_localSeq.min hχ, fun n ↦ ?_, ?_⟩
  · -- Stop each original martingale stage at the countable-range auxiliary time.
    have hstage := (hM.stopIndicator_localSeq n).stopIndicator_of_countable_range
      (hχ.isStoppingTime n) (hχcount n)
    simpa only [stopIndicator_stopIndicator, Pi.inf_apply, inf_comm] using hstage
  · -- Transfer the bounds back to `M`; they are preserved by stopping once more.
    filter_upwards [heq, hbound] with ω heqω hb n t
    have hs (t : ι) : stopIndicator (min hM.localSeq χ n) M t ω =
        stopIndicator (hM.localSeq n) (stopIndicator (χ n) Y) t ω := by
      rw [stopIndicator_stopIndicator]
      exact stopIndicator_apply_congr rfl fun u _ ↦ (heqω u).symm
    simp only [hs]
    refine prop_stopIndicator_of_prop (p := fun f : ι → E ↦ ∀ t,
      ‖f t - f ⊥‖ ≤ (n : ℝ) + 1 ∧ ‖f t‖ ≤ 2 * (n : ℝ) + 1) (fun t ↦ ?_)
      (fun f u _ hf t ↦ ?_) (hb n) t
    · simp only [Pi.zero_apply, sub_self, norm_zero]
      constructor <;> positivity
    · simpa only [min_eq_left bot_le] using hf (min t u)

end ProbabilityTheory.Locally
