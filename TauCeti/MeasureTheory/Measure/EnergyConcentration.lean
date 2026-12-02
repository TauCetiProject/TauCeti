/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Concentration of energy on a compact metric space

For a sequence of finite measures of bounded mass, the large atoms of a weak subsequential limit
identify the concentration points. On balls about those points, the measures eventually exceed
any smaller threshold. Off the concentration set, a sufficiently small closed ball has eventually
subthreshold mass.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Theorem 31.3.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- In a finite measure space there are finitely many singletons of mass at least a positive
threshold, and their number times the threshold is bounded by the total mass. -/
theorem Measure.finite_setOf_le_measure_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ≥0} (hε : 0 < ε) :
    let B : Set X := {x | (ε : ℝ≥0∞) ≤ μ {x}}
    B.Finite ∧ (B.ncard : ℝ≥0∞) * ε ≤ μ univ := by
  classical
  intro B
  have hcard (T : Finset X) (hT : (T : Set X) ⊆ B) :
      (T.card : ℝ≥0∞) * ε ≤ μ univ := by
    have hdisj : (T : Set X).PairwiseDisjoint (fun x ↦ ({x} : Set X)) := by
      intro x _ y _ hxy
      simpa using hxy
    calc
      (T.card : ℝ≥0∞) * ε = ∑ _x ∈ T, (ε : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, μ {x} := Finset.sum_le_sum fun x hx ↦ hT hx
      _ = μ (⋃ x ∈ T, {x}) :=
        (measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hB : B.Finite := by
    by_contra hinf
    obtain ⟨S, hSB, hS, hSn⟩ :=
      Set.Infinite.exists_subset_ncard_eq hinf (⌊μ.real univ / ε⌋₊ + 1)
    have h := hcard hS.toFinset (by simpa using hSB)
    rw [← Set.ncard_eq_toFinset_card S hS, hSn] at h
    have hr := (ENNReal.toReal_le_toReal (h.trans_lt (measure_lt_top μ univ)).ne
      (measure_ne_top μ univ)).2 h
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at hr
    have hlt : μ.real univ / ε < ⌊μ.real univ / ε⌋₊ + 1 := Nat.lt_floor_add_one _
    have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    exact (not_lt_of_ge hr) (by exact_mod_cast (div_lt_iff₀ hεr).1 hlt)
  exact ⟨hB, by simpa only [Set.ncard_eq_toFinset_card B hB] using hcard hB.toFinset (by simp)⟩

namespace FiniteMeasure

/-- A sequence of finite measures of uniformly bounded mass on a compact metric space has a
weakly convergent subsequence. At each atom of the limit of mass at least `ε`, every open ball
eventually has mass above any strictly smaller threshold. Off those atoms there is a closed ball
of positive radius with eventually subthreshold mass. -/
theorem exists_subseq_finite_energy_concentration {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → FiniteMeasure X)
    {C ε : ℝ≥0} (hC : ∀ i, (μ i).mass ≤ C) (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure X, Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      let B : Set X := {x | (ε : ℝ≥0∞) ≤ (ν : Measure X) {x}}
      B.Finite ∧ (B.ncard : ℝ≥0∞) * ε ≤ C ∧
      (∀ x ∉ B, ∃ r > 0, ∀ᶠ i in atTop, (μ (φ i) : Measure X) (closedBall x r) < ε) ∧
      ∀ x ∈ B, ∀ r > 0, ∀ ε' : ℝ≥0∞, ε' < ε →
        ∀ᶠ i in atTop, ε' < (μ (φ i) : Measure X) (ball x r) := by
  obtain ⟨ν, hν, φ, hφ, hlim⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C).tendsto_subseq hC
  obtain ⟨hB, hcount⟩ := (ν : Measure X).finite_setOf_le_measure_singleton hε
  refine ⟨φ, hφ, ν, hlim, hB, hcount.trans ?_, ?_, ?_⟩
  · rw [← ennreal_mass]
    exact_mod_cast hν
  · intro x hx
    have hx' : (ν : Measure X) {x} < ε := lt_of_not_ge hx
    obtain ⟨V, hxV, hVo, hV⟩ := ({x} : Set X).exists_isOpen_lt_of_lt _ hx'
    obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds (hxV (mem_singleton x)))
    exact ⟨r, hr, eventually_lt_of_limsup_lt
      ((limsup_measure_closed_le_of_tendsto hlim isClosed_closedBall).trans_lt
        ((measure_mono hrV).trans_lt hV))⟩
  · intro x hx r hr ε' hε'
    let χ := thickenedIndicator hr ({x} : Set X)
    have hball (m : Measure X) : ∫⁻ y, (χ y : ℝ≥0∞) ∂m ≤ m (ball x r) := by
      rw [← lintegral_indicator_one measurableSet_ball]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ ball x r
      · simpa only [indicator_of_mem hy, Pi.one_apply, ENNReal.coe_le_one_iff] using
          thickenedIndicator_le_one hr {x} y
      · rw [indicator_of_notMem hy, thickenedIndicator_zero hr {x}
          (by rwa [thickening_singleton])]
        simp
    have hlt : ε' < ∫⁻ y, (χ y : ℝ≥0∞) ∂(ν : Measure X) :=
      (hε'.trans_le hx).trans_le
        (measure_le_lintegral_thickenedIndicator _ (measurableSet_singleton x) hr)
    exact ((tendsto_iff_forall_lintegral_tendsto.1 hlim χ).eventually_const_lt hlt).mono
      fun i hi ↦ hi.trans_le (hball _)

end FiniteMeasure

end MeasureTheory
