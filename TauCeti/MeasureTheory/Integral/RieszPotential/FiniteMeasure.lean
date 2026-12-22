/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import Mathlib.Tactic.TypeStar

/-!
# Riesz potentials of finite measures

The Riesz potential of a finite measure is finite at Haar-almost every point for positive
orders up to the dimension. The kernel is locally integrable in the Haar variable and bounded
outside the unit ball about its pole.
-/

public section

open Filter Metric Module Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

open TauCeti

/-- The Riesz potential of a finite measure of positive order at most the dimension is finite
at Haar-almost every point. It is the potential of the constant function `1` for that measure. -/
theorem ae_rieszPotential_const_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E) [ν.IsAddHaarMeasure] [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 < α) (hαd : α ≤ finrank ℝ E) :
    ∀ᵐ p ∂ν, rieszPotential μ α (fun _ ↦ (1 : ℝ)) p < ∞ := by
  by_cases heq : α = (finrank ℝ E : ℝ)
  · exact Eventually.of_forall fun _ ↦ by simp [rieszPotential_def, heq]
  have hd : 0 < finrank ℝ E := by exact_mod_cast hα.trans_le hαd
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set s : ℝ := α - finrank ℝ E with hs_def
  have hs : s < 0 := sub_neg.mpr (lt_of_le_of_ne hαd heq)
  let K : E → ℝ≥0∞ := (ball 0 1).indicator fun z ↦ ‖z‖ₑ ^ s
  have hkernel : Measurable (fun z : E ↦ ‖z‖ₑ ^ s) := by fun_prop
  have hK : Measurable K := hkernel.indicator measurableSet_ball
  have hKfinite : (∫⁻ z, K z ∂ν) < ∞ := by
    simp only [K, lintegral_indicator measurableSet_ball]
    have hs_dim : -(finrank ℝ E : ℝ) < s := by dsimp only [s]; linarith
    have hclosed := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := ν) hs_dim
      (R := 1) (by positivity) (0 : E)
    simp only [zero_sub, eNorm_neg] at hclosed
    exact (lintegral_mono_set ball_subset_closedBall).trans_lt
      (hclosed.trans_lt ENNReal.ofReal_lt_top)
  have hprod : Measurable fun z : E × E ↦ K (z.1 - z.2) :=
    hK.comp (measurable_fst.sub measurable_snd)
  have hpotential : ∀ᵐ p ∂ν, (∫⁻ y, K (p - y) ∂μ) < ∞ := by
    refine ae_lt_top (hprod.lintegral_prod_right' (ν := μ)) ?_
    rw [lintegral_lintegral_swap (μ := ν) (ν := μ) (f := fun p y ↦ K (p - y)) hprod.aemeasurable]
    simp_rw [lintegral_sub_right_eq_self (μ := ν) K, lintegral_const]
    exact ENNReal.mul_ne_top hKfinite.ne (measure_ne_top μ univ)
  filter_upwards [hpotential] with p hp
  simp only [rieszPotential_def, eNorm_one, mul_one]
  rw [← hs_def]
  calc
    (∫⁻ y, ‖p - y‖ₑ ^ s ∂μ) ≤ ∫⁻ y, K (p - y) + 1 ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : p - y ∈ ball (0 : E) 1
      · simp only [K, indicator_of_mem hy]
        exact le_self_add
      · refine (ENNReal.rpow_le_one_of_one_le_of_neg ?_ hs).trans le_add_self
        have hnorm : 1 ≤ ‖p - y‖ := by simpa [mem_ball, dist_eq_norm] using hy
        simpa using ENNReal.ofReal_le_ofReal hnorm
    _ < ∞ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨hp, measure_lt_top μ univ⟩

end MeasureTheory.Measure
