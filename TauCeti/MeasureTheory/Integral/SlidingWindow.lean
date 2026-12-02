/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating finite sums over sliding windows

For each frequency `f n`, the centres of windows containing it form an interval of
length `2r`. This gives the Bochner integral of a finite sliding sum, as well as an
integrated energy bound from a pointwise estimate on each short sum.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Finset

/-- A finite sum in sliding frequency windows belongs to every Lebesgue space as a
function of the centre. The coefficients and frequencies need not be distinct. -/
theorem memLp_sum_filter_mem_Ico {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (a : ι → E) (f : ι → ℝ) (r : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : ℝ ↦ ∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), a n) p volume := by
  classical
  have h (n : ι) : MemLp ((Set.Ioc (f n - r) (f n + r)).indicator (fun _ ↦ a n)) p volume :=
    memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (Or.inr measure_Ioc_lt_top.ne)
  refine (memLp_finsetSum S fun n _ ↦ h n).ae_eq (ae_of_all _ fun x ↦ ?_)
  simp only [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ico, sub_le_iff_le_add, sub_lt_iff_lt_add,
    and_comm]

/-- Integrating the short sums of a sequence against Lebesgue measure on the centres
counts every coefficient with weight `2r`. -/
theorem integral_sum_filter_mem_Ico {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Finset ι) (a : ι → E) (f : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ℝ, ∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), a n) = (2 * r) • ∑ n ∈ S, a n := by
  classical
  let g (n : ι) := (Set.Ioc (f n - r) (f n + r)).indicator (fun _ ↦ a n)
  have hg (n : ι) : Integrable (g n) :=
    (integrableOn_const measure_Ioc_lt_top.ne eNorm_ne_top).integrable_indicator measurableSet_Ioc
  calc
    _ = ∫ x : ℝ, ∑ n ∈ S, g n x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [g, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ico, sub_le_iff_le_add,
        sub_lt_iff_lt_add, and_comm]
    _ = ∑ n ∈ S, ∫ x : ℝ, g n x := integral_finsetSum S fun n _ ↦ hg n
    _ = _ := by
      rw [smul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      have hlen : f n + r - (f n - r) = 2 * r := by ring
      dsimp only [g]
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, hlen,
        max_eq_left (by positivity)]

/-- A pointwise short-sum energy bound with constant `C` integrates to a bound with
constant `2r C`. This applies in particular to the local large sieve on a logarithmic
frequency window. -/
theorem integral_sum_mul_norm_sum_filter_mem_Ico_sq_le {ι κ E : Type*} [NormedAddCommGroup E]
    (P : Finset ι) (S : Finset κ) (w : ι → ℝ) (b : ι → κ → E) (a f : κ → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (h : ∀ x : ℝ,
      ∑ i ∈ P, w i * ‖∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), b i n‖ ^ 2 ≤
        C * ∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), a n) :
    (∫ x : ℝ, ∑ i ∈ P, w i * ‖∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), b i n‖ ^ 2) ≤
      (2 * r * C) * ∑ n ∈ S, a n := by
  classical
  have hl (i : ι) : Integrable fun x : ℝ ↦
      w i * ‖∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), b i n‖ ^ 2 :=
    ((S.memLp_sum_filter_mem_Ico (b i) f r 2).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have ha := memLp_one_iff_integrable.mp (S.memLp_sum_filter_mem_Ico a f r 1)
  calc
    _ ≤ ∫ x : ℝ, C * ∑ n ∈ S with f n ∈ Set.Ico (x - r) (x + r), a n :=
      integral_mono (integrable_finsetSum P fun i _ ↦ hl i) (ha.const_mul _) h
    _ = (2 * r * C) * ∑ n ∈ S, a n := by
      rw [integral_const_mul, integral_sum_filter_mem_Ico S a f hr, smul_eq_mul]
      ring

end Finset
