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
# Essential suprema of scalar Rademacher sums

For a finite family of independent fair signs and real coefficients, the L∞ norm of
the scalar sum is the sum of the coefficient moduli. Independence ensures that the
sign pattern aligning every coefficient has positive probability. This is the real
counterpart of the scalar phase-sum endpoint formula.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The essential supremum of a finite scalar sum with independent fair real signs is
the sum of the coefficient moduli, on any realization of the signs. -/
theorem eLpNorm_sum_mul_top_eq_sum_nnnorm_of_rademacherMeasure
    {μ : Measure Ω} {r : ι → Ω → ℝ}
    (hind : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ)
    (x : ι → ℝ) :
    eLpNorm (fun ω ↦ ∑ i, r i ω * x i) ∞ μ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
  classical
  have := hind.isProbabilityMeasure
  let ν := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  let S : (ι → ℝ) → ℝ := fun z ↦ ∑ i, z i * x i
  have hS : Continuous S := by fun_prop
  have hR : AEMeasurable (fun ω i ↦ r i ω) μ := .of_eval fun i ↦ (hr i).aemeasurable
  have hlaw : μ.map (fun ω i ↦ r i ω) = ν := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hr i).aemeasurable]
    simp only [(hr _).map_eq, ν]
  have hmap := eLpNorm_map_measure (p := ∞) hS.aestronglyMeasurable hR
  simp only [Function.comp_def, S] at hmap
  rw [← hmap, hlaw,
    eLpNorm_exponent_top hS.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    have hsign : ∀ᵐ z ∂ν, ∀ i, ‖z i‖ = 1 := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval
        (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).quasiMeasurePreserving.ae
        ((HasLaw.id).ae_norm_eq_one_of_rademacherMeasure)
    filter_upwards [hsign] with z hz
    refine (eNorm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_norm, norm_mul, hz, one_mul, ofReal_norm, eNorm_eq_nnNorm]
  · let z : ι → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
    have hz : z ∈ ν.support := by
      simp [ν, z, Set.mem_pi, apply_ite]
    have hsum : S z = ∑ i, ‖x i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [z, Real.norm_eq_abs]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hn : ‖S z‖ₑ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
      rw [hsum, ← ofReal_norm, Real.norm_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _]
      simp only [ofReal_norm, eNorm_eq_nnNorm]
    rw [← hn]
    exact TauCeti.le_essSup_of_lowerSemicontinuousAt hS.eNorm.continuousAt.lowerSemicontinuousAt hz

end ProbabilityTheory.iIndepFun
