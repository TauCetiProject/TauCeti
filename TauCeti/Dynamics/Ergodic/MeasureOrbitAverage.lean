/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Orbit averages of probability measures

Averaging the pushforwards of an arbitrary probability measure over a finite orbit segment
gives another probability measure. Weak cluster points of long such averages are invariant,
even when the initial probability law varies with the horizon.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Cesàro average of the first n pushforwards of a measure. -/
noncomputable def measureOrbitAverage (T : X → X) (μ : Measure X) (n : ℕ) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, μ.map (T^[j])

theorem measureOrbitAverage_apply (T : X → X) (μ : Measure X) (n : ℕ) (s : Set X) :
    measureOrbitAverage T μ n s = (n : ℝ≥0∞)⁻¹ *
      ∑ j ∈ Finset.range n, μ.map (T^[j]) s := by
  rw [measureOrbitAverage, smul_apply, sum_apply]
  rfl

/-- For a nonzero horizon, the orbit average of a probability measure is a probability. -/
theorem isProbabilityMeasure_measureOrbitAverage {T : X → X} (hT : Measurable T)
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure (measureOrbitAverage T μ n) := by
  refine ⟨?_⟩
  rw [measureOrbitAverage_apply]
  have h (j : ℕ) : μ.map (T^[j]) univ = 1 := by
    rw [Measure.map_apply (hT.iterate j) MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

section Compact

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  {T : X → X}

/-- Integration against an orbit average is the ordinary average of integrals along its orbit. -/
theorem integral_measureOrbitAverage (hT : Measurable T) (μ : ProbabilityMeasure X)
    (g : C(X, ℝ)) (n : ℕ) :
    ∫ x, g x ∂(measureOrbitAverage T μ n) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, g (T^[j] x) ∂(μ : Measure X) := by
  rw [measureOrbitAverage, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      integral_map (hT.iterate j).aemeasurable g.continuous.aestronglyMeasurable
  · intro j _
    let _ : IsProbabilityMeasure ((μ : Measure X).map (T^[j])) :=
      (Measure.isProbabilityMeasure_map_iff (hT.iterate j).aemeasurable).2 inferInstance
    exact g.integrable _

private theorem norm_integral_comp_sub_integral_measureOrbitAverage_le
    (hT : Continuous T) (μ : ProbabilityMeasure X) (g : C(X, ℝ)) (n : ℕ) :
    ‖(∫ x, g (T x) ∂(measureOrbitAverage T μ n)) -
        ∫ x, g x ∂(measureOrbitAverage T μ n)‖ ≤ 2 * ‖g‖ / n := by
  have hC : (fun x ↦ g (T x)) = ⇑(g.comp ⟨T, hT⟩) := rfl
  rw [hC, integral_measureOrbitAverage hT.measurable μ (g.comp ⟨T, hT⟩),
    integral_measureOrbitAverage hT.measurable μ g, ← mul_sub, norm_mul]
  let F (j : ℕ) := ∫ x, g (T^[j] x) ∂(μ : Measure X)
  have hF (j : ℕ) : ‖F j‖ ≤ ‖g‖ := by
    simpa only [probReal_univ, mul_one] using (norm_integral_le_of_norm_le_const
      (μ := (μ : Measure X))
      (Eventually.of_forall fun x ↦ g.norm_coe_le_norm (T^[j] x)))
  have htel : (∑ j ∈ Finset.range n, ∫ x, (g.comp ⟨T, hT⟩) (T^[j] x) ∂(μ : Measure X)) -
      (∑ j ∈ Finset.range n, F j) = F n - F 0 := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← Function.iterate_succ_apply']
    change (∑ j ∈ Finset.range n, F (j + 1)) - ∑ j ∈ Finset.range n, F j = F n - F 0
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
  change ‖(n : ℝ)⁻¹‖ *
      ‖(∑ j ∈ Finset.range n, ∫ x, (g.comp ⟨T, hT⟩) (T^[j] x) ∂(μ : Measure X)) -
        (∑ j ∈ Finset.range n, F j)‖ ≤ _
  rw [htel, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm (2 * ‖g‖)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hF n, hF 0]))
    (by positivity)

/-- A weak cluster point of long orbit averages is invariant, even if the input laws vary. -/
theorem mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage [HasOuterApproxClosed X]
    (hT : Continuous T) {F : Filter ℕ} (hF : F ≤ atTop) {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X}
    (hν : MapClusterPt ν F fun n ↦
      ⟨measureOrbitAverage T (μ n) (n + 1),
        isProbabilityMeasure_measureOrbitAverage hT.measurable (μ n) (Nat.succ_ne_zero n)⟩) :
    ν ∈ invariantProbabilities T := by
  refine (mem_invariantProbabilities_iff_map_eq hT.measurable).2
    (ProbabilityMeasure.toMeasure_injective ?_)
  rw [ProbabilityMeasure.toMeasure_map]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [integral_map hT.aemeasurable g.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hν ?_
  have h0 : Tendsto (fun n : ℕ ↦ 2 * ‖g‖ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖)).comp (tendsto_add_atTop_nat 1)
  exact (squeeze_zero_norm (fun n ↦ norm_integral_comp_sub_integral_measureOrbitAverage_le
    hT (μ n) g (n + 1)) h0).mono_left hF

end Compact

end TauCeti
