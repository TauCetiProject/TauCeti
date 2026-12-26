/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality for integrals of powers of norms

For a natural number `k` and `g, h ∈ Lᵏ⁺¹`, Hölder's inequality reads
`∫ ‖g‖ᵏ ‖h‖ ≤ ‖g‖ᵏ ‖h‖` with the `Lᵏ⁺¹` norms on the right. The case `h = g` is an equality,
`MeasureTheory.lpNorm_natCast_pow_eq_integral_norm_pow`.

## Main results

* `MeasureTheory.MemLp.integrable_norm_pow_mul_norm`,
  `MeasureTheory.MemLp.integral_norm_pow_mul_norm_le`: the integrability of `‖g‖ᵏ ‖h‖` and Hölder's
  inequality for it.
* `MeasureTheory.MemLp.integral_norm_add_norm_pow_mul_norm_sub_le`: Hölder's inequality for the
  function `(‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖`, which bounds the difference of the values of a
  `k`-homogeneous polynomial at `f` and at `g`.
-/

public section

namespace MeasureTheory

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {k : ℕ} {f g : α → E} {h : α → F}

/-- If `g` and `h` are in `Lᵏ⁺¹`, then `‖g‖ᵏ ‖h‖` is integrable. -/
theorem MemLp.integrable_norm_pow_mul_norm (hg : MemLp g (k + 1 : ℕ) μ)
    (hh : MemLp h (k + 1 : ℕ) μ) : Integrable (fun x ↦ ‖g x‖ ^ k * ‖h x‖) μ := by
  refine ((hg.integrable_norm_pow k.succ_ne_zero).add
    (hh.integrable_norm_pow k.succ_ne_zero)).mono'
    ((hg.aestronglyMeasurable.norm.pow k).mul hh.aestronglyMeasurable.norm)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  rcases le_total ‖g x‖ ‖h x‖ with hx | hx
  · calc ‖g x‖ ^ k * ‖h x‖ ≤ ‖h x‖ ^ k * ‖h x‖ := by gcongr
      _ ≤ _ := by rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity)
  · calc ‖g x‖ ^ k * ‖h x‖ ≤ ‖g x‖ ^ k * ‖g x‖ := by gcongr
      _ ≤ _ := by rw [← pow_succ]; exact le_add_of_nonneg_right (by positivity)

/-- **Hölder's inequality for a power and one more factor**: `∫ ‖g‖ᵏ ‖h‖ ≤ ‖g‖ᵏ ‖h‖`, with the
`Lᵏ⁺¹` norms of `g` and `h` on the right. -/
theorem MemLp.integral_norm_pow_mul_norm_le (hg : MemLp g (k + 1 : ℕ) μ)
    (hh : MemLp h (k + 1 : ℕ) μ) :
    ∫ x, ‖g x‖ ^ k * ‖h x‖ ∂μ ≤ lpNorm g (k + 1 : ℕ) μ ^ k * lpNorm h (k + 1 : ℕ) μ := by
  have hroot (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : (t ^ (k + 1)) ^ (j / (k + 1 : ℕ) : ℝ) = t ^ j := by
    rw [← Real.rpow_natCast_mul ht, mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
  have H := TauCeti.integral_rpow_mul_rpow_le (.of_forall fun x ↦ by positivity)
    (.of_forall fun x ↦ by positivity) (hg.integrable_norm_pow k.succ_ne_zero)
    (hh.integrable_norm_pow k.succ_ne_zero) (p := k / (k + 1 : ℕ)) (q := (1 : ℕ) / (k + 1 : ℕ))
    (by positivity) (by positivity) (by push_cast; field_simp)
  rw [← lpNorm_natCast_pow_eq_integral_norm_pow hg.aestronglyMeasurable k.succ_ne_zero,
    ← lpNorm_natCast_pow_eq_integral_norm_pow hh.aestronglyMeasurable k.succ_ne_zero] at H
  simpa only [hroot _ (norm_nonneg _), hroot _ lpNorm_nonneg, pow_one] using H

/-- If `f` and `g` are in `Lᵏ`, then `(‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖` is integrable. -/
theorem MemLp.integrable_norm_add_norm_pow_mul_norm_sub (hf : MemLp f k μ) (hg : MemLp g k μ)
    (hk : k ≠ 0) : Integrable (fun x ↦ (‖f x‖ + ‖g x‖) ^ (k - 1) * ‖f x - g x‖) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ((hf.norm.add hg.norm).integrable_norm_pow_mul_norm (hf.sub hg)).congr
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Real.norm_of_nonneg (by positivity)]

/-- **Hölder's inequality for the difference of `k`-homogeneous densities**: for `f` and `g` in
`Lᵏ`, `∫ (‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖ ≤ (‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖`, with the `Lᵏ` norms on the right. -/
theorem MemLp.integral_norm_add_norm_pow_mul_norm_sub_le (hf : MemLp f k μ) (hg : MemLp g k μ)
    (hk : k ≠ 0) :
    ∫ x, (‖f x‖ + ‖g x‖) ^ (k - 1) * ‖f x - g x‖ ∂μ ≤
      (lpNorm f k μ + lpNorm g k μ) ^ (k - 1) * lpNorm (f - g) k μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hle := lpNorm_add_le hf.norm (g := fun x ↦ ‖g x‖) (by exact_mod_cast Nat.le_add_left 1 m)
  rw [lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable] at hle
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hle ⊢
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans_le
    (((hf.norm.add hg.norm).integral_norm_pow_mul_norm_le (hf.sub hg)).trans ?_)
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [Real.norm_of_nonneg (by positivity)]
  · gcongr <;> exact lpNorm_nonneg

end MeasureTheory
