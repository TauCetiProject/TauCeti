/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Support

/-!
# Essential suprema of Rademacher sums

The essential supremum of a finite vector sum with independent fair signs is the
supremum over all deterministic sign tuples. For real scalar coefficients, this is
the sum of the coefficient moduli: independence ensures that the sign pattern
aligning every coefficient has positive probability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The essential supremum of a finite independent sign sum is its supremum over all
sign tuples, also for an incomplete ambient seminormed space. -/
theorem eLpNorm_sum_smul_top_eq_iSup_of_rademacherMeasure
    {μ : Measure Ω} {r : ι → Ω → ℝ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (hind : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ)
    (x : ι → X) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) ∞ μ = ⨆ z : ι → ℤˣ, ‖∑ i, z i • x i‖ₑ := by
  classical
  have := hind.isProbabilityMeasure
  let ν := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  let S : (ι → ℝ) → X := fun z ↦ ∑ i, z i • x i
  have hS : Continuous S := by fun_prop
  have hR : AEMeasurable (fun ω i ↦ r i ω) μ := .of_eval fun i ↦ (hr i).aemeasurable
  have hlaw : μ.map (fun ω i ↦ r i ω) = ν := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hr i).aemeasurable]
    simp only [(hr _).map_eq, ν]
  have hmap := eLpNorm_map_measure (p := ∞) hS.aestronglyMeasurable hR
  simp only [Function.comp_def, S] at hmap
  rw [← hmap, hlaw, eLpNorm_exponent_top hS.aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm,
    TauCeti.essSup_eq_iSup_support _ hS.eNorm.lowerSemicontinuous Measure.support_mem_ae]
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    have hy' : ∀ i, y i = -1 ∨ y i = 1 := by
      simpa [ν, Set.mem_pi] using hy
    let z : ι → ℤˣ := fun i ↦ if y i = 1 then 1 else -1
    have hz : S y = ∑ i, z i • x i := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hy' i with hi | hi <;> norm_num [z, hi]
    exact hz ▸ le_iSup (fun z : ι → ℤˣ ↦ ‖∑ i, z i • x i‖ₑ) z
  · refine iSup_le fun z ↦ ?_
    let y : ι → ℝ := fun i ↦ ((z i : ℤ) : ℝ)
    have hy : y ∈ ν.support := by
      simp only [ν, Measure.support_pi, TauCeti.Probability.support_rademacherMeasure,
        Set.mem_pi, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, forall_true_left]
      intro i
      rcases Int.units_eq_one_or (z i) with h | h <;> simp [y, h]
    refine le_iSup₂_of_le y hy ?_
    simp [S, y, Int.cast_smul_eq_zsmul, Units.smul_def]

/-- The essential supremum of a finite scalar sum with independent fair real signs is
the sum of the coefficient moduli, on any realization of the signs. -/
theorem eLpNorm_sum_mul_top_eq_sum_nnnorm_of_rademacherMeasure
    {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hind : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ)
    (x : ι → ℝ) :
    eLpNorm (fun ω ↦ ∑ i, r i ω * x i) ∞ μ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
  classical
  have h := hind.eLpNorm_sum_smul_top_eq_iSup_of_rademacherMeasure hr x
  simp only [smul_eq_mul] at h
  rw [h]
  apply le_antisymm
  · refine iSup_le fun z ↦ (eNorm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rcases Int.units_eq_one_or (z i) with h | h <;> simp [h, eNorm_eq_nnNorm]
  · let z : ι → ℤˣ := fun i ↦ if 0 ≤ x i then 1 else -1
    have hsum : (∑ i, z i • x i) = ((∑ i, ‖x i‖₊ : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_sum, coe_nnNorm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [z, Real.norm_eq_abs]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hn : ‖∑ i, z i • x i‖ₑ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
      simp [hsum, ← ofReal_norm, -NNReal.coe_sum, -coe_nnNorm]
    exact hn ▸ le_iSup (fun z : ι → ℤˣ ↦ ‖∑ i, z i • x i‖ₑ) z

end ProbabilityTheory.iIndepFun
