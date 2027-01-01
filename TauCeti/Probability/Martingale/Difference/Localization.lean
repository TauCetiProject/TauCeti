/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.MeasureTheory.MeasurableSpace.Collapse
public import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.Measure.Map.Atomless
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Collapse
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Localizing finite martingale differences

Finite Lᵖ difference tests can be transported from a measurable event to the
ambient space. Extend the differences by zero and reveal all information off the
event at time zero. This preserves local centering and keeps the filtration
σ-finite even when the complement has infinite measure.

On a nonzero atomless σ-finite space this realizes arbitrary finite probability
laws with a common scaling of weighted sums. The construction comes from
`MeasureTheory.Measure.cubeBound_iff_lpDifferences` for uniform Boolean cubes.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.LpDifferences

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ} {d : Fin n → Ω → E}

/-- Extend finite Lᵖ differences under a restricted measure by zero. Joining the
filtration with the algebra collapsing the event reveals its complement completely
and adds no information on the event. -/
theorem indicator_of_restrict [SigmaFinite μ] {s : Set Ω}
    (hd : LpDifferences (μ.restrict s) F p d) (hs : MeasurableSet s) :
    LpDifferences μ (F ⊔ Filtration.const ℕ (m.collapse s) (m.collapse_le s)) p
      (fun i ↦ s.indicator (d i)) := by
  let G := F ⊔ Filtration.const ℕ (m.collapse s) (m.collapse_le s)
  have hG (j : ℕ) : G j = F j ⊔ m.collapse s := by
    simp only [G, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
  have hle (j : ℕ) : m.collapse s ≤ G j := by rw [hG]; exact le_sup_right
  have hfg (j : ℕ) : F j ≤ G j := by rw [hG]; exact le_sup_left
  let := hd.sigmaFiniteFiltration
  have : SigmaFiniteFiltration μ G := by
    have := sigmaFinite_trim_collapse (μ := μ.restrict sᶜ) (s := s) (by simp [hs])
    refine ⟨fun j ↦ ?_⟩
    have := sigmaFiniteTrim_mono (μ := μ.restrict sᶜ) (G.le j) (hle j)
    have := sigmaFiniteTrim_mono (μ := μ.restrict s) (G.le j) (hfg j)
    rw [← Measure.restrict_compl_add_restrict hs (μ := μ), trim_add]
    infer_instance
  rw [lpDifferences_iff] at hd
  refine (lpDifferences_iff (F := G)).mpr fun i ↦ ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg, he⟩ := (hd i).1
    exact ⟨s.indicator g, (hg.mono (hfg _)).indicator
      (hle _ _ (MeasurableSpace.measurableSet_collapse_self hs)),
      (ae_eq_restrict_iff_indicator_ae_eq hs).mp he⟩
  · exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (hd i).2.1
  · intro A hA hμA
    have htrace : G i ≤ eventuallyMeasurableSpace (F i) (ae (μ.restrict s)) := by
      rw [hG]
      refine sup_le le_eventuallyMeasurableSpace fun B hB ↦ ?_
      rcases (MeasurableSpace.measurableSet_collapse_iff.mp hB).2 with h | h
      · exact eventuallyMeasurableSet_of_mem_filter ((ae_restrict_mem hs).mono fun _ hx ↦ h hx)
      · exact ⟨∅, @MeasurableSet.empty Ω (F i), eventuallyEqSet_empty.mpr
          ((ae_restrict_mem hs).mono fun _ hx ↦ disjoint_right.mp h hx)⟩
    obtain ⟨B, hB, he⟩ := htrace A hA
    obtain ⟨hint, hz⟩ := (hd i).2.2 B hB (by
      rw [← measure_congr he]
      exact (Measure.restrict_apply_le _ _).trans_lt hμA)
    rw [IntegrableOn, integrable_indicator_iff hs, IntegrableOn, integral_indicator hs,
      Measure.restrict_comm hs, Measure.restrict_congr_set he]
    exact ⟨hint, hz⟩

/-- Realize differences from a finite discrete probability space on any nonzero atomless
σ-finite space. All scalar-weighted sums acquire the same positive finite norm factor,
provided the scalar action preserves zero. -/
theorem exists_lpDifferences_of_noAtoms [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure μ] (hd : LpDifferences μ F p d)
    {Ω' : Type*} [m' : MeasurableSpace Ω'] (ν : Measure Ω') [SigmaFinite ν] [NeZero ν]
    [NoAtoms ν] (S : Type*) [SMulZeroClass S E] :
    ∃ (G : Filtration ℕ m') (e : Fin n → Ω' → E) (k : ℝ≥0∞),
      LpDifferences ν G p e ∧ k ≠ 0 ∧ k ≠ ∞ ∧ ∀ a : Fin n → S,
        eLpNorm (fun ω ↦ ∑ i, a i • e i ω) p ν =
          k * eLpNorm (fun z ↦ ∑ i, a i • d i z) p μ := by
  obtain ⟨s, hs, -, hpos, hfin⟩ :=
    ν.exists_subset_measure_lt_top MeasurableSet.univ (Measure.measure_univ_pos.mpr (NeZero.ne ν))
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
  have : NoAtoms (ν.restrict s) := NoAtoms.restrict hs.nullMeasurableSet
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨r, hr⟩ := NoAtoms.exists_measurePreserving_of_finite (μ := ν.restrict s)
    (ν := ν s • μ) (by simp)
  refine ⟨_, _, ν s ^ (1 / p).toReal,
    ((hd.smul_measure hfin.ne).comap_of_measurePreserving hr).indicator_of_restrict hs,
    (ENNReal.rpow_pos hpos hfin.ne).ne', ENNReal.rpow_ne_top_of_ne_zero hpos.ne' hfin.ne,
    fun a ↦ ?_⟩
  have he : (fun ω ↦ ∑ i, a i • s.indicator (d i ∘ r) ω) =
      s.indicator ((fun z ↦ ∑ i, a i • d i z) ∘ r) := by
    funext ω
    by_cases hw : ω ∈ s <;> simp [hw]
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_comp_measurePreserving .of_discrete hr, eLpNorm_smul_measure_of_ne_zero hpos.ne',
    smul_eq_mul]

end TauCeti.LpDifferences
