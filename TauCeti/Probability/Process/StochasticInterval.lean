/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Predictable stochastic intervals

For stopping times `σ` and `τ` on a raw filtration, the stochastic intervals `(σ,τ]`
and `[0,τ]` are predictable. An event known at `σ` can also be imposed on `(σ,τ]`.
Consequently, cutting a predictable integrand off at a stopping time preserves
predictability. No right continuity or completeness of the filtration is needed.
Stopping at a stopping time, `(t, ω) ↦ (min t (τ ω), ω)`, is measurable for the predictable
sigma-algebra on any linearly ordered index with a bottom element, so a stopped strongly
predictable process is strongly predictable.
On any linearly ordered time index, half-open stochastic intervals `[σ, τ)` (and their
restrictions to an event) equal differences of closed stochastic rays `[σ, ∞) \ [τ, ∞)`.

The lower integral of a nonnegative integrand cut off at `τ` is the stopped cumulative
integral. This pathwise identity includes infinite energies and infinite stopping times;
taking `f s ω = ‖H s ω‖ₑ ^ 2` identifies the square energy of the cutoff integrand
with the stopped square energy. In particular, it does not replace an infinite energy
by the fallback value of a Bochner integral.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §2 and Chapter 3, §2.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]
  {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- The part of the stochastic ray `(σ,∞)` lying over an event known at `σ` is predictable. -/
theorem IsStoppingTime.measurableSet_predictable_lt_inter (hσ : IsStoppingTime ℱ σ)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[ℱ.predictable] {p : ι × Ω | σ p.2 < p.1 ∧ p.2 ∈ A} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  let S := D ∪ {s : ι | ∃ t, s ⋖ t}
  have hSc : S.Countable := hDc.union countable_setOfPred_covBy_right
  have hS (s t : ι) (hst : s < t) : ∃ q ∈ S, s ≤ q ∧ q < t := by
    by_cases hst' : s ⋖ t
    · exact ⟨s, Or.inr ⟨t, hst'⟩, le_rfl, hst⟩
    · obtain ⟨q, hqD, hsq, hqt⟩ := hDd.exists_mem_open isOpen_Ioo
        ((not_covBy_iff_exists_mem_Ioo hst).mp hst')
      exact ⟨q, Or.inl hqD, hsq.le, hqt⟩
  have he : {p : ι × Ω | σ p.2 < p.1 ∧ p.2 ∈ A} =
      ⋃ q ∈ S, Ioi q ×ˢ (A ∩ {ω | σ ω ≤ q}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_inter_iff]
    constructor
    · rintro ⟨hp, hA⟩
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hp)
      obtain ⟨q, hqS, hsq, hqt⟩ := hS s p.1 (WithTop.coe_lt_coe.mp (hs ▸ hp))
      exact ⟨q, hqS, hqt, hA, hs ▸ WithTop.coe_le_coe.mpr hsq⟩
    · rintro ⟨q, _, hqt, hA, hsq⟩
      exact ⟨hsq.trans_lt (WithTop.coe_lt_coe.mpr hqt), hA⟩
  rw [he]
  exact MeasurableSet.biUnion hSc fun q _ ↦
    measurableSet_predictable_Ioi_prod (((hσ.measurableSet A).mp hA).2 q)

/-- The stochastic ray `(τ,∞)` is predictable, even when `τ` is not a predictable time. -/
theorem IsStoppingTime.measurableSet_predictable_lt (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] {p : ι × Ω | τ p.2 < p.1} := by
  simpa using hτ.measurableSet_predictable_lt_inter (A := univ) MeasurableSet.univ

/-- The stochastic interval `[0,τ]` is predictable, including its time-zero section. -/
theorem IsStoppingTime.measurableSet_predictable_ge (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} := by
  simpa only [compl_ofPred, not_lt] using hτ.measurableSet_predictable_lt.compl

/-- The stochastic interval `(σ,τ]` is predictable. No ordering between the two times
is assumed; the interval is empty on paths where `τ ≤ σ`. -/
theorem IsStoppingTime.measurableSet_predictable_Ioc (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] {p : ι × Ω | σ p.2 < p.1 ∧ (p.1 : WithTop ι) ≤ τ p.2} :=
  hσ.measurableSet_predictable_lt.inter hτ.measurableSet_predictable_ge

/-- An event known at the left stopping time can be imposed on `(σ,τ]` while retaining
predictable measurability. -/
theorem IsStoppingTime.measurableSet_predictable_Ioc_inter (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[ℱ.predictable]
      {p : ι × Ω | σ p.2 < p.1 ∧ (p.1 : WithTop ι) ≤ τ p.2 ∧ p.2 ∈ A} := by
  convert (hσ.measurableSet_predictable_lt_inter hA).inter
    hτ.measurableSet_predictable_ge using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

variable {E : Type*} [TopologicalSpace E] [Zero E] {H : ι → Ω → E}

/-- Killing a predictable integrand after a stopping time preserves predictability.
This is a cutoff, not the process that keeps its value at the stopping time thereafter. -/
theorem IsStronglyPredictable.ite_le (hH : IsStronglyPredictable ℱ H)
    (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (fun t ω ↦ if (t : WithTop ι) ≤ τ ω then H t ω else 0) := by
  classical
  exact StronglyMeasurable.ite hτ.measurableSet_predictable_ge hH stronglyMeasurable_const

/-- Restricting a predictable integrand to a stochastic interval `(σ,τ]` preserves
predictability. The left endpoint is excluded and the right endpoint is included. -/
theorem IsStronglyPredictable.ite_Ioc (hH : IsStronglyPredictable ℱ H)
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ
      (fun t ω ↦ if σ ω < t ∧ (t : WithTop ι) ≤ τ ω then H t ω else 0) := by
  classical
  exact StronglyMeasurable.ite (hσ.measurableSet_predictable_Ioc hτ) hH
    stronglyMeasurable_const

end MeasureTheory

namespace TauCeti

variable {Ω ι : Type*} [LinearOrder ι] [Nonempty ι] [MeasurableSpace ι]
  [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]

/-- Cutting a nonnegative integrand off at a random time stops its cumulative lower
integral from any fixed left endpoint. This identity is pathwise, requires no measurability
of the random time or integrand, and remains valid for infinite energies and infinite
random times. -/
theorem setLIntegral_ite_le_eq_stoppedProcess (f : ι → Ω → ℝ≥0∞)
    (τ : Ω → WithTop ι) (μ : Measure ι) (a t : ι) (ω : Ω) :
    (∫⁻ s in Ioc a t, if (s : WithTop ι) ≤ τ ω then f s ω else 0 ∂μ) =
      stoppedProcess (fun u ω ↦ ∫⁻ s in Ioc a u, f s ω ∂μ) τ t ω := by
  classical
  by_cases ht : (t : WithTop ι) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp [((WithTop.coe_le_coe.mpr hs.2).trans ht)]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (lt_of_not_ge ht))
    have hut : u ≤ t := WithTop.coe_le_coe.mp (hu ▸ (le_of_not_ge ht))
    rw [stoppedProcess_eq_of_ge (le_of_not_ge ht), ← hu]
    simp only [WithTop.untopD_coe, WithTop.coe_le_coe]
    have he : (fun s ↦ if s ≤ u then f s ω else 0) = (Iic u).indicator (fun s ↦ f s ω) := by
      ext s
      by_cases hs : s ≤ u <;> simp [hs]
    rw [he, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioc_of_le hut]

end TauCeti

namespace TauCeti

/-- A half-open stochastic interval `[σ, τ)` restricted to an event `A` is the difference of the
closed stochastic ray `[σ, ∞)` restricted to `A` and the closed stochastic ray `[τ, ∞)`. -/
theorem stochasticIco_inter_eq_sdiff {ι Ω : Type*} [LinearOrder ι]
    (σ τ : Ω → WithTop ι) (A : Set Ω) :
    {p : ι × Ω | σ p.2 ≤ p.1 ∧ (p.1 : WithTop ι) < τ p.2 ∧ p.2 ∈ A} =
      {p : ι × Ω | σ p.2 ≤ p.1 ∧ p.2 ∈ A} \ {p : ι × Ω | τ p.2 ≤ p.1} := by
  ext p
  simp only [mem_ofPred_eq, mem_sdiff, not_le]
  tauto

/-- A half-open stochastic interval `[σ, τ)` is the difference of the closed stochastic rays
`[σ, ∞)` and `[τ, ∞)`. -/
theorem stochasticIco_eq_sdiff {ι Ω : Type*} [LinearOrder ι]
    (σ τ : Ω → WithTop ι) :
    {p : ι × Ω | σ p.2 ≤ p.1 ∧ (p.1 : WithTop ι) < τ p.2} =
      {p : ι × Ω | σ p.2 ≤ p.1} \ {p : ι × Ω | τ p.2 ≤ p.1} := by
  simpa using stochasticIco_inter_eq_sdiff σ τ Set.univ

end TauCeti

namespace MeasureTheory

section Stopped

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  {ℱ : Filtration ι m} {τ : Ω → WithTop ι}

/-- For a stopping time `τ`, the stopping map `(t, ω) ↦ (min t (τ ω), ω)` is measurable from
the predictable sigma-algebra to itself. The minimum is never `⊤`, so `untopA` recovers it. -/
theorem IsStoppingTime.measurable_predictable_stopped (hτ : IsStoppingTime ℱ τ) :
    Measurable[ℱ.predictable, ℱ.predictable]
      (fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2)) := by
  have hcoe (t : ι) (ω : Ω) :
      (((min (t : WithTop ι) (τ ω)).untopA : ι) : WithTop ι) = min (t : WithTop ι) (τ ω) := by
    rw [WithTop.untopA_eq_untop ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne,
      WithTop.coe_untop]
  -- The stopped time is `⊥` exactly when the time is `⊥` or `τ ω = ⊥`.
  have hbot (t : ι) (ω : Ω) :
      (min (t : WithTop ι) (τ ω)).untopA = ⊥ ↔ t = ⊥ ∨ τ ω ≤ ((⊥ : ι) : WithTop ι) := by
    rw [← WithTop.coe_inj, hcoe]
    simp
  -- The stopped time exceeds `i` exactly when both the time and `τ ω` exceed `i`.
  have hlt (i t : ι) (ω : Ω) :
      i < (min (t : WithTop ι) (τ ω)).untopA ↔ i < t ∧ (i : WithTop ι) < τ ω := by
    rw [← WithTop.coe_lt_coe, hcoe, lt_min_iff, WithTop.coe_lt_coe]
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
  · have he : (fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2)) ⁻¹' ({⊥} ×ˢ A) =
        {⊥} ×ˢ A ∪ univ ×ˢ (A ∩ {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)}) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_prod, mem_singleton_iff, hbot, mem_union, mem_univ,
        true_and, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [MeasurableSpace.map_def, he]
    exact (measurableSet_predictable_singleton_bot_prod hA).union
      (measurableSet_predictable_univ_prod (hA.inter (hτ ⊥)))
  · have he : (fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2)) ⁻¹' (Ioi i ×ˢ A) =
        Ioi i ×ˢ (A ∩ {ω | (i : WithTop ι) < τ ω}) := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_prod, mem_Ioi, hlt, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [MeasurableSpace.map_def, he]
    refine measurableSet_predictable_Ioi_prod (hA.inter ?_)
    simpa only [compl_ofPred, not_le] using (hτ i).compl

/-- A strongly predictable process stopped at a stopping time is strongly predictable. -/
theorem IsStronglyPredictable.stoppedProcess {E : Type*} [TopologicalSpace E]
    {X : ι → Ω → E} (hX : IsStronglyPredictable ℱ X) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (stoppedProcess X τ) :=
  -- The uncurried stopped process is the uncurried process composed with the stopping map.
  StronglyMeasurable.comp_measurable hX hτ.measurable_predictable_stopped

end Stopped

end MeasureTheory
