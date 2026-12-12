/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumberTheory.Discrepancy.Star
public import TauCeti.Analysis.BoundedVariation.MeasureComparison
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Koksma's inequality for finite real samples

The integration error of a nonempty finite sample in the closed unit interval is bounded by the
product of the sample's star discrepancy and the variation of the integrand. The general
comparison on an arbitrary closed interval is in `MeasureComparison`.

## References

* O. Strauch and Š. Porubský, *Distribution of Sequences*, Theorem 1.9.0.3.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section

variable {f : ℝ → ℝ} {D : ℝ}

/-- If a signed measure has mass zero on the unit interval and the absolute value of
its mass on each initial interval `[0,a)` is at most `D`, the integrals of
a function of bounded variation against its two Jordan parts on the unit interval differ
by at most `D` times the variation. -/
theorem bv_empirical_integral_bound (σ : SignedMeasure ℝ) (hf : BoundedVariationOn f (Icc 0 1))
    (hm : σ (Icc 0 1) = 0)
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |σ (Ico 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.posPart) -
      ∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.negPart| ≤
      D * (eVariationOn f (Icc 0 1)).toReal := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Icc, sub_eq_zero] at hm
  refine abs_setIntegral_sub_le_mul_variation_of_cuts zero_le_one hf hm (fun a ha ↦ ?_)
  · rw [← σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Ico]
    exact ho a ha

end

section

open TauCeti.Probability

/-- Koksma's inequality for the average over a nonempty sample in the closed unit interval.
The integrand may jump at the sample points. -/
theorem koksma {n : ℕ} (x : Fin n → ℝ) (hn : n ≠ 0) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 1)) :
    |(∑ i, f (x i)) / n - ∫ t in Icc (0 : ℝ) 1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal * starDiscrepancy x := by
  have hi := setIntegral_empiricalFiniteMeasure_of_forall_mem measurableSet_Icc hx f
  rw [Fintype.card_fin, smul_eq_mul, ← div_eq_inv_mul] at hi
  rw [← hi, mul_comm]
  refine abs_setIntegral_sub_le_mul_variation_of_cuts zero_le_one hf ?_ ?_
  · rw [empiricalFiniteMeasure_real_eq_card_filter measurableSet_Icc]
    simp [hx, Real.volume_real_Icc_of_le zero_le_one,
      div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  · intro a ha
    rw [empiricalFiniteMeasure_real_eq_card_filter measurableSet_Ico,
      Real.volume_real_Ico_of_le ha.1, sub_zero]
    simpa [mem_Ico, fun i ↦ (hx i).1] using abs_card_filter_div_sub_le_starDiscrepancy x hn ha

end

end TauCeti
