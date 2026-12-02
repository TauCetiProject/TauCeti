/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Integrals over sets of bounded overlap

If at most `K` members of a finite indexed family of measurable sets contain any given
point, summing the integrals of a nonnegative function over the sets costs at most `K`
times its integral. For sets of uniformly bounded measure, this also controls the sum of
powers of local `L¹` masses by a single global moment.
-/

public section

open Finset Set
open scoped ENNReal NNReal

namespace MeasureTheory

open Classical in
/-- The sum of the integrals over a finite indexed family of sets of multiplicity at most `K`
is bounded by `K` times the full integral. The multiplicity bound need only hold almost
everywhere, and distinct indices may specify the same set. -/
theorem sum_setIntegral_le_of_card_filter_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (s : Finset ι) (W : ι → Set α) (hW : ∀ i ∈ s, MeasurableSet (W i)) (K : ℕ)
    (hK : ∀ᵐ x ∂μ, ((s.filter fun i ↦ x ∈ W i).card) ≤ K) :
    ∑ i ∈ s, (∫ x in W i, f x ∂μ) ≤ K * ∫ x, f x ∂μ := by
  classical
  calc
    _ = ∑ i ∈ s, ∫ x, (W i).indicator f x ∂μ :=
      Finset.sum_congr rfl fun i hi ↦ (integral_indicator (hW i hi)).symm
    _ = ∫ x, ∑ i ∈ s, (W i).indicator f x ∂μ :=
      (integral_finsetSum s fun i hi ↦ hf.indicator (hW i hi)).symm
    _ ≤ ∫ x, (K : ℝ) * f x ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun i hi ↦ hf.indicator (hW i hi))
        (hf.const_mul _) ?_
      filter_upwards [hK, hf₀] with x hx hx₀
      simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hx₀
    _ = _ := integral_const_mul _ _

open Classical in
/-- A finite family of measurable sets of measure at most `B` and multiplicity at most `K`
has sum of local `L¹` masses to the power `n + 1` bounded by `B^n K` times the global moment. -/
theorem sum_pow_setIntegral_norm_le_of_card_filter_le {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {n : ℕ}
    (hf : MemLp f (↑(n + 1) : ℝ≥0∞) μ) (s : Finset ι) (W : ι → Set α)
    (hW : ∀ i ∈ s, MeasurableSet (W i)) (B : ℝ≥0) (hB : ∀ i ∈ s, μ (W i) ≤ (B : ℝ≥0∞))
    (K : ℕ) (hK : ∀ᵐ x ∂μ, (s.filter fun i ↦ x ∈ W i).card ≤ K) :
    ∑ i ∈ s, (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) ≤
      (B : ℝ) ^ n * K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ := by
  have hlocal (i : ι) (hi : i ∈ s) : (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) ≤
      (B : ℝ) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ := by
    by_cases hz : μ (W i) = 0
    · simp [Measure.restrict_eq_zero.mpr hz]
    have hfin : μ (W i) < ∞ := (hB i hi).trans_lt ENNReal.coe_lt_top
    have : IsFiniteMeasure (μ.restrict (W i)) := isFiniteMeasure_restrict.mpr hfin.ne
    have hb : 0 < μ.real (W i) := ENNReal.toReal_pos hz hfin.ne
    have hfi : IntegrableOn (fun x ↦ ‖f x‖) (W i) μ :=
      ((hf.restrict _).integrable (by exact_mod_cast Nat.succ_pos n)).norm
    have h := (convexOn_pow (𝕜 := ℝ) (n + 1)).map_set_average_le
      (continuous_id.pow _).continuousOn isClosed_Ici hz hfin.ne
      (.of_forall fun x ↦ norm_nonneg (f x)) hfi
      (hf.integrable_norm_pow (Nat.succ_ne_zero n)).integrableOn
    simp only [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_pow] at h
    have hscaled : (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) * μ.real (W i) ≤
        (μ.real (W i) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ) * μ.real (W i) := calc
      _ ≤ (∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ) * μ.real (W i) ^ (n + 1) :=
        (div_le_div_iff₀ (by positivity) hb).mp h
      _ = _ := by rw [pow_succ (μ.real (W i))]; ring
    have hreal : μ.real (W i) ≤ (B : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (hB i hi)
    exact (le_of_mul_le_mul_right hscaled hb).trans (by gcongr)
  calc
    _ ≤ ∑ i ∈ s, (B : ℝ) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ := Finset.sum_le_sum hlocal
    _ ≤ (B : ℝ) ^ n * (K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_setIntegral_le_of_card_filter_le (hf.integrable_norm_pow (Nat.succ_ne_zero n))
          (.of_forall fun x ↦ by positivity) s W hW K hK) (by positivity)
    _ = _ := by ring

end MeasureTheory
