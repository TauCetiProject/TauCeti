/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Integrals over sets of bounded overlap

If at most `K` members of a finite indexed family of measurable sets contain any given
point, summing the integrals of a nonnegative function over the sets costs at most `K`
times its integral. For sets of uniformly bounded measure, this also controls the sum of
powers of local `L¹` masses by a single global moment. In particular, one can count the
sets on which the integral of a product is large but one of its factors is bounded.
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

/-- The power-mean inequality on a finite-measure set: the `(n + 1)`-st power of the local
`L¹` mass is bounded by the `n`-th power of the measure times the local `(n + 1)`-st moment. -/
theorem pow_setIntegral_norm_le_measureReal_pow_mul {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {n : ℕ} {W : Set α}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ (n + 1)) W μ) (hfin : μ W < ∞) :
    (∫ x in W, ‖f x‖ ∂μ) ^ (n + 1) ≤
      μ.real W ^ n * ∫ x in W, ‖f x‖ ^ (n + 1) ∂μ := by
  by_cases hz : μ W = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  have hb : 0 < μ.real W := ENNReal.toReal_pos hz hfin.ne
  have h := TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow
    (γ := (↑(n + 1) : ℝ)) (by exact_mod_cast Nat.succ_pos n)
    (by simpa only [Real.rpow_natCast] using hf)
  simp only [Real.rpow_natCast] at h
  simp only [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_pow] at h
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ (∫ x in W, ‖f x‖ ^ (n + 1) ∂μ) * μ.real W ^ (n + 1) :=
      (div_le_div_iff₀ (by positivity) hb).mp h
    _ = _ := by rw [pow_succ (μ.real W)]; ring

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
    have hreal : μ.real (W i) ≤ (B : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (hB i hi)
    exact (pow_setIntegral_norm_le_measureReal_pow_mul
      (hf.integrable_norm_pow (Nat.succ_ne_zero n)).integrableOn
      ((hB i hi).trans_lt ENNReal.coe_lt_top)).trans (by gcongr)
  calc
    _ ≤ ∑ i ∈ s, (B : ℝ) ^ n * ∫ x in W i, ‖f x‖ ^ (n + 1) ∂μ := Finset.sum_le_sum hlocal
    _ ≤ (B : ℝ) ^ n * (K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_setIntegral_le_of_card_filter_le (hf.integrable_norm_pow (Nat.succ_ne_zero n))
          (.of_forall fun x ↦ by positivity) s W hW K hK) (by positivity)
    _ = _ := by ring

open Classical in
/-- Count the sets of a bounded-overlap family on which the product `f * g` has `L¹` mass at
least `c`, but `g` has norm at most `A`. The count is controlled by the global `(n + 1)`-st
moment of `f`, the measure bound `B` and the overlap bound `K`. -/
theorem card_mul_pow_le_of_setIntegral_norm_mul_ge {α ι E : Type*} [MeasurableSpace α]
    [NonUnitalNormedRing E] {μ : Measure α} {f g : α → E} {n : ℕ}
    (hf : MemLp f (↑(n + 1) : ℝ≥0∞) μ) (s : Finset ι) (W : ι → Set α)
    (hW : ∀ i ∈ s, MeasurableSet (W i)) (B : ℝ≥0) (hB : ∀ i ∈ s, μ (W i) ≤ (B : ℝ≥0∞))
    (K : ℕ) (hK : ∀ᵐ x ∂μ, (s.filter fun i ↦ x ∈ W i).card ≤ K) (A c : ℝ≥0)
    (hg : ∀ i ∈ s, ∀ᵐ x ∂μ.restrict (W i), ‖g x‖ ≤ A)
    (hc : ∀ i ∈ s, (c : ℝ) ≤ ∫ x in W i, ‖f x * g x‖ ∂μ) :
    (s.card : ℝ) * (c : ℝ) ^ (n + 1) ≤
      (A : ℝ) ^ (n + 1) * (B : ℝ) ^ n * K * ∫ x, ‖f x‖ ^ (n + 1) ∂μ := by
  have hm (i : ι) (hi : i ∈ s) : (c : ℝ) ≤ A * ∫ x in W i, ‖f x‖ ∂μ := by
    have : IsFiniteMeasure (μ.restrict (W i)) :=
      isFiniteMeasure_restrict.mpr ((hB i hi).trans_lt ENNReal.coe_lt_top).ne
    have hfi := ((hf.restrict (W i)).integrable (by exact_mod_cast Nat.succ_pos n)).norm
    refine (hc i hi).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hfi.const_mul _) ?_
    filter_upwards [hg i hi] with x hx
    exact (norm_mul_le _ _).trans (by
      rw [mul_comm (A : ℝ)]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  calc
    _ = ∑ _ ∈ s, (c : ℝ) ^ (n + 1) := by simp
    _ ≤ (A : ℝ) ^ (n + 1) * ∑ i ∈ s, (∫ x in W i, ‖f x‖ ∂μ) ^ (n + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ c.coe_nonneg (hm i hi) _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (sum_pow_setIntegral_norm_le_of_card_filter_le hf s W hW B hB K hK)
        (by positivity : 0 ≤ (A : ℝ) ^ (n + 1))

end MeasureTheory
