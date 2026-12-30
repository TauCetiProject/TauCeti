/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Squared triangle inequality for lower square energies

The lower Lebesgue integral of `‖f - g‖ₑ ^ 2` is at most twice the sum of the lower integrals of
`‖f - h‖ₑ ^ 2` and `‖g - h‖ₑ ^ 2`. Only the first of the two summands needs to be almost
everywhere measurable, and the integrals may be infinite.

## Main statements

* `TauCeti.lintegral_enorm_add_sq_le_two_mul`: the squared triangle inequality for sums.
* `TauCeti.lintegral_enorm_sub_sq_le_two_mul`: the squared triangle inequality through an
  intermediate function, integrated against an arbitrary measure.
* `TauCeti.lintegral_add_sq_le_of_le`: Minkowski's inequality for lower square energies, with only
  one of the two summands almost everywhere measurable.
* `TauCeti.ae_eq_iff_lintegral_enorm_sub_sq_eq_zero`: characterization of almost-everywhere
  equality by vanishing lower square energy.
* `TauCeti.lintegral_ofReal_finsetSum_mul_norm_sq_le`: integrated Cauchy–Schwarz bound for the
  squared finite sum `∑ l ∈ s, Λ * ‖h l x‖`.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If the first squared norm is a.e. measurable, the lower square energy of a sum
 is at most twice the sum of the energies. -/
theorem lintegral_enorm_add_sq_le_two_mul [TopologicalSpace E] [ESeminormedAddMonoid E]
    {f g : α → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ 2) μ) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ ≤
      2 * ((∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) + ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) := by
  rw [← lintegral_add_left' hf, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x ↦ ?_
  refine (pow_le_pow_left₀ zero_le (eNorm_add_le (f x) (g x)) 2).trans ?_
  simpa [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f x‖ₑ ‖g x‖ₑ one_le_two

/-- **Squared triangle inequality for lower square energies.** The lower square energy of
`f - g` is at most twice the sum of those of `f - h` and `g - h`. -/
theorem lintegral_enorm_sub_sq_le_two_mul [SeminormedAddGroup E] {f g h : α → E}
    (hfh : AEMeasurable (fun x ↦ ‖f x - h x‖ₑ ^ 2) μ) :
    ∫⁻ x, ‖f x - g x‖ₑ ^ 2 ∂μ ≤
      2 * ((∫⁻ x, ‖f x - h x‖ₑ ^ 2 ∂μ) + ∫⁻ x, ‖g x - h x‖ₑ ^ 2 ∂μ) := by
  simpa only [sub_add_sub_cancel, eNorm_sub_rev (h _) (g _)] using
    lintegral_enorm_add_sq_le_two_mul (f := fun x ↦ f x - h x) (g := fun x ↦ h x - g x) hfh

/-- **Minkowski's inequality for lower square energies.** If `∫⁻ f² ≤ r²` and `∫⁻ g² ≤ s²`, then
`∫⁻ (f + g)² ≤ (r + s)²`. Only `g` needs to be almost everywhere measurable. -/
theorem lintegral_add_sq_le_of_le {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {r s : ℝ≥0∞}
    (hf : ∫⁻ x, f x ^ 2 ∂μ ≤ r ^ 2) (hgs : ∫⁻ x, g x ^ 2 ∂μ ≤ s ^ 2) :
    ∫⁻ x, (f x + g x) ^ 2 ∂μ ≤ (r + s) ^ 2 := by
  have hsqrt {a t : ℝ≥0∞} (h : a ≤ t ^ 2) : a ^ (2⁻¹ : ℝ) ≤ t :=
    (ENNReal.rpow_inv_le_iff (z := 2) two_pos).mpr (h.trans_eq (ENNReal.rpow_two t).symm)
  obtain ⟨k, hk, hkle, hkint⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ (f x + g x) ^ 2
  have hu : AEMeasurable (fun x ↦ k x ^ (2⁻¹ : ℝ) - g x) μ :=
    (hk.pow_const _).aemeasurable.sub hg
  have hule : ∫⁻ x, (k x ^ (2⁻¹ : ℝ) - g x) ^ 2 ∂μ ≤ r ^ 2 :=
    (lintegral_mono fun x ↦ pow_le_pow_left (tsub_le_iff_right.mpr (hsqrt (hkle x))) 2).trans hf
  -- Minkowski's inequality in `L²` for the two almost everywhere measurable functions.
  have hmink := ENNReal.lintegral_Lp_add_le hu hg (p := 2) one_le_two
  simp only [ENNReal.rpow_two, Pi.add_apply, one_div] at hmink
  rw [hkint, ← ENNReal.rpow_two (r + s), ← ENNReal.rpow_inv_le_iff two_pos]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by norm_num)).trans
    (hmink.trans (add_le_add (hsqrt hule) (hsqrt hgs)))
  calc k x = (k x ^ (2⁻¹ : ℝ)) ^ 2 := by
        rw [← ENNReal.rpow_two]
        exact (ENNReal.rpow_inv_rpow two_ne_zero (k x)).symm
    _ ≤ (k x ^ (2⁻¹ : ℝ) - g x + g x) ^ 2 := pow_le_pow_left le_tsub_add 2

/-- Two functions agree almost everywhere on an arbitrary measure space if and only if the lower
integral of their squared extended norm difference vanishes. -/
theorem ae_eq_iff_lintegral_enorm_sub_sq_eq_zero {E : Type*} [NormedAddCommGroup E]
    {f g : α → E} (hfg : AEMeasurable (fun x ↦ ‖f x - g x‖ₑ ^ 2) μ) :
    f =ᵐ[μ] g ↔ ∫⁻ x, ‖f x - g x‖ₑ ^ 2 ∂μ = 0 := by
  rw [lintegral_eq_zero_iff' hfg]
  simp only [Filter.EventuallyEq, Pi.zero_apply,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), eNorm_eq_zero, sub_eq_zero]

variable [SeminormedAddCommGroup E]

/-- **Integrated Cauchy–Schwarz bound for scaled norm sums.** For a finite family of functions
`h l : α → E` with almost everywhere measurable squared extended norms, the lower Lebesgue
integral of `(∑ l ∈ s, Λ * ‖h l x‖) ^ 2` is at most
`s.card * Λ ^ 2 * ∑ l ∈ s, ∫⁻ x, ‖h l x‖ₑ ^ 2 ∂μ`. -/
theorem lintegral_ofReal_finsetSum_mul_norm_sq_le {ι : Type*} {s : Finset ι}
    {h : ι → α → E} (hh : ∀ l ∈ s, AEMeasurable (fun x ↦ ‖h l x‖ₑ ^ 2) μ) (Λ : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((∑ l ∈ s, Λ * ‖h l x‖) ^ 2) ∂μ ≤
      ENNReal.ofReal (s.card * Λ ^ 2) * ∑ l ∈ s, ∫⁻ x, ‖h l x‖ₑ ^ 2 ∂μ := by
  have hpt (x : α) : ENNReal.ofReal ((∑ l ∈ s, Λ * ‖h l x‖) ^ 2) ≤
      ENNReal.ofReal (s.card * Λ ^ 2) * ∑ l ∈ s, ‖h l x‖ₑ ^ 2 := by
    have hsq : (∑ l ∈ s, Λ * ‖h l x‖) ^ 2 ≤ (s.card * Λ ^ 2) * ∑ l ∈ s, ‖h l x‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun l ↦ Λ * ‖h l x‖)
      simpa only [mul_pow, ← Finset.mul_sum, mul_assoc] using this
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    have hcard_nonneg : (0 : ℝ) ≤ s.card * Λ ^ 2 := by positivity
    simp [ENNReal.ofReal_mul hcard_nonneg,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (lintegral_mono hpt).trans_eq (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' s hh])

end TauCeti
