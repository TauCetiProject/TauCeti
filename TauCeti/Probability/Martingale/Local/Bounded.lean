/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.CountableStopping
public import TauCeti.Probability.Process.CountableLevelLocalizer
public import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Stopping.Basic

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

-- Pathwise bounds for the particular level-localizer and initial-cutoff construction below.
open scoped Classical in
omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [NormedSpace ℝ E]
  [CompleteSpace E] in
private theorem bounded_native_stage {Y : ι → Ω → E}
    (τ η : Ω → WithTop ι) (n : ℕ) (ω : Ω)
    (heq : ∀ t, Y t ω = M t ω)
    (hb : ∀ t, ‖stoppedProcess Y η t ω - Y ⊥ ω‖ ≤ (n : ℝ) + 1) :
    let χ := {ω | ‖Y ⊥ ω‖ ≤ (n : ℝ)}.piecewise η (fun _ ↦ ⊥)
    let ρ := min τ χ
    ∀ t, let Z := stopIndicator ρ M
      ‖Z t ω - Z ⊥ ω‖ ≤ (n : ℝ) + 1 ∧ ‖Z t ω‖ ≤ 2 * (n : ℝ) + 1 := by
  classical
  intro χ ρ t
  have hρη : ρ ω ≤ η ω := by
    refine (min_le_right _ _).trans ?_
    by_cases hn : ‖Y ⊥ ω‖ ≤ (n : ℝ) <;> simp [χ, hn]
  have hcenter : ‖stoppedProcess M ρ t ω - M ⊥ ω‖ ≤ (n : ℝ) + 1 := by
    apply stoppedProcess_mem (s := {x | ‖x - M ⊥ ω‖ ≤ (n : ℝ) + 1}) (fun u hu ↦ ?_) t
    have h := hb u
    rw [stoppedProcess_eq_of_le (hu.trans hρη), heq u, heq ⊥] at h
    exact h
  dsimp only
  rw [stopIndicator_eq_indicator, stopIndicator_eq_indicator]
  by_cases hpos : ⊥ < ρ ω
  · have hn : ‖Y ⊥ ω‖ ≤ (n : ℝ) := by
      by_contra hn
      have : ρ ω ≤ ⊥ := (min_le_right _ _).trans (by simp [χ, hn])
      exact (not_lt_of_ge this) hpos
    have hinit : ‖M ⊥ ω‖ ≤ (n : ℝ) := by simpa only [heq ⊥] using hn
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpos, ↓reduceIte]
    rw [stoppedProcess_bot M ρ]
    have hnorm := norm_add_le (stoppedProcess M ρ t ω - M ⊥ ω) (M ⊥ ω)
    rw [sub_add_cancel] at hnorm
    exact ⟨hcenter, by linarith⟩
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpos, ↓reduceIte, sub_self, norm_zero]
    constructor <;> positivity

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
  classical
  -- Use an adapted surrogate only to construct stopping times; retain M in the stopped stages.
  obtain ⟨Y, hY, heq⟩ := hM.exists_stronglyAdapted_ae_eq fun _ h ↦ h.stronglyAdapted
  have hcY : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
    filter_upwards [hc, heq] with ω hω heqω
    simpa only [heqω] using hω
  have hcovY : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → Y t ω = Y s ω := by
    filter_upwards [hcov, heq] with ω hω heqω
    simpa only [heqω] using hω
  obtain ⟨η, hη, hcount, _, hbound⟩ :=
    hY.exists_isLocalizingSequence_countable_range_level hcY hcovY
  let A (n : ℕ) := {ω | ‖Y ⊥ ω‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet[ℱ ⊥] (A n) :=
    measurableSet_le (hY ⊥).norm.measurable measurable_const
  have hAmono : Monotone A := by
    intro n k hnk ω hω
    have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    exact le_trans hω hnk'
  -- The initial cutoff is essential: stopping alone does not bound a nonintegrable M₀.
  let χ (n : ℕ) := (A n).piecewise (η n) (fun _ ↦ ⊥)
  have hχcount (n : ℕ) : (range (χ n)).Countable := by
    rw [range_piecewise]
    exact ((hcount n).mono (image_subset_range _ _)).union
      ((countable_singleton ⊥).mono (by simp))
  have hχ : IsLocalizingSequence ℱ χ P :=
    hη.piecewise_bot hA hAmono (ae_of_all _ fun ω ↦
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖Y ⊥ ω‖))
  let ρ := min hM.localSeq χ
  have hρ : IsLocalizingSequence ℱ ρ P := hM.isLocalizingSequence_localSeq.min hχ
  refine ⟨ρ, hρ, fun n ↦ ?_, ?_⟩
  · -- Stop each original martingale stage at the countable-range auxiliary time.
    have hstage := (hM.stopIndicator_localSeq n).stopIndicator_of_countable_range
      (hχ.isStoppingTime n) (hχcount n)
    simpa only [stopIndicator_stopIndicator, ρ, Pi.inf_apply, inf_comm] using hstage
  · -- Transfer the pathwise level bounds back to M, then account for the initial cutoff.
    filter_upwards [heq, hbound] with ω heqω hb n t
    exact bounded_native_stage (hM.localSeq n) (η n) n ω heqω (hb n).2 t

end ProbabilityTheory.Locally
