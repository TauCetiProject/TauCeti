/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.MeanInequalities

/-!
# Minkowski's inequalities for finite families in mixed norms

For a finite family of functions `fᵢ : α → ℝ≥0∞` and exponents `t, p`, compare the `Lᵖ` norm of
the pointwise `ℓᵗ` norm `(∑ᵢ fᵢ ^ t) ^ (1 / t)` with the `ℓᵗ` norm of the `Lᵖ` norms `‖fᵢ‖ₚ`.
Minkowski's inequality gives one comparison on each side of the diagonal `t = p`:

* for `t ≤ p`, `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)`, by the triangle inequality in
  `L^{p / t}` applied to the functions `fᵢ ^ t`;
* for `p ≤ t < ∞`, `(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ`, by Minkowski's integral
  inequality for finite sums in `ℓ^{t / p}`, applied to the functions `fᵢ ^ p`.

Minkowski's integral inequality for a finite family,
`(∑ᵢ (∫⁻ fᵢ) ^ p) ^ (1 / p) ≤ ∫⁻ (∑ᵢ fᵢ ^ p) ^ (1 / p)` for `1 ≤ p`, is the special case of
`TauCeti.lintegral_Lp_lintegral_le` in which one of the two measures is the counting measure on a
finite set. We prove it here directly by Hölder's inequality, which needs no σ-finiteness of the
measure `μ`.

These inequalities transfer bounds between a Banach space `X` and the Bochner space `Lᵖ(X)` whose
norm is computed fibrewise, for instance for martingale type and cotype.

## Main results

* `TauCeti.sum_Lp_lintegral_le`: Minkowski's integral inequality for a finite family.
* `TauCeti.eLpNorm_rpow_sum_rpow_le`: `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)` for
  `0 < t` and `t ≤ p`.
* `TauCeti.rpow_sum_eLpNorm_rpow_le`: `(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ` for
  `0 < t` and `p ≤ t`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.19.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Minkowski's integral inequality for a finite family.** For `1 ≤ p`, the `ℓᵖ` norm of the
integrals of finitely many functions is at most the integral of their pointwise `ℓᵖ` norm:
`(∑ᵢ (∫⁻ fᵢ) ^ p) ^ (1 / p) ≤ ∫⁻ (∑ᵢ fᵢ ^ p) ^ (1 / p)`. The measure need not be σ-finite. -/
theorem sum_Lp_lintegral_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ p) ^ (1 / p) ≤ ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set W := ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) ∂μ
  have hW : AEMeasurable (fun x ↦ (∑ i ∈ s, f i x ^ p) ^ (1 / p)) μ :=
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const p).pow_const _
  -- Each integral is at most `W`, since each `fᵢ` is at most the pointwise `ℓᵖ` norm.
  have hle (i : ι) (hi : i ∈ s) : ∫⁻ x, f i x ∂μ ≤ W := lintegral_mono fun x ↦ by
    calc f i x = (f i x ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑ j ∈ s, f j x ^ p) ^ (1 / p) := by
          gcongr
          exact single_le_sum (f := fun j ↦ f j x ^ p) (fun _ _ ↦ zero_le) hi
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [W, div_one, ENNReal.rpow_one]
    exact (lintegral_finsetSum' s hf).symm.le
  set V := ∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ p
  -- If some integral is infinite, so is `W`.
  by_cases hVtop : V = ∞
  · obtain ⟨i, hi, h⟩ := ENNReal.sum_eq_top.1 hVtop
    rw [ENNReal.rpow_eq_top_iff_of_pos hp0] at h
    have hWtop := hle i hi
    rw [h, top_le_iff] at hWtop
    rw [hWtop]
    exact le_top
  rcases eq_or_ne V 0 with hV0 | hV0
  · rw [hV0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  -- Hölder's inequality with the conjugate exponent `q` gives `V ≤ W * V ^ (1 / q)`.
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have key : V ≤ W * V ^ (1 / q) := by
    calc V = ∑ i ∈ s, (∫⁻ x, f i x ∂μ) * (∫⁻ x, f i x ∂μ) ^ (p - 1) := by
          refine sum_congr rfl fun i _ ↦ ?_
          have := ENNReal.rpow_add_of_nonneg (x := ∫⁻ x, f i x ∂μ) 1 (p - 1) zero_le_one
            (by linarith)
          rwa [add_sub_cancel, ENNReal.rpow_one] at this
      _ = ∫⁻ x, ∑ i ∈ s, f i x * (∫⁻ x, f i x ∂μ) ^ (p - 1) ∂μ := by
          rw [lintegral_finsetSum' s fun i hi ↦ (hf i hi).mul_const _]
          exact sum_congr rfl fun i hi ↦ (lintegral_mul_const'' _ (hf i hi)).symm
      _ ≤ ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) * V ^ (1 / q) ∂μ := by
          refine lintegral_mono fun x ↦ (ENNReal.inner_le_Lp_mul_Lq s _ _ hpq).trans_eq ?_
          rw [show ∑ i ∈ s, ((∫⁻ x, f i x ∂μ) ^ (p - 1)) ^ q = V from
            sum_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]]
      _ = W * V ^ (1 / q) := lintegral_mul_const'' _ hW
  -- Cancel `V ^ (1 / q)`, which is positive and finite.
  have hq0 : 0 < 1 / q := one_div_pos.2 hpq.symm.pos
  have hsplit : V ^ (1 / p) * V ^ (1 / q) = V := by
    rw [← ENNReal.rpow_add _ _ hV0 hVtop, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hV0)
    hq0.le).ne' (ENNReal.rpow_ne_top_of_nonneg hq0.le hVtop)).1 (hsplit.trans_le key)

/-- **Minkowski's inequality in `Lᵖ(ℓᵗ)` below the diagonal.** For `0 < t` with `t ≤ p`, the `Lᵖ`
norm of the pointwise `ℓᵗ` norm of finitely many functions is at most the `ℓᵗ` norm of their `Lᵖ`
norms: `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)`. -/
theorem eLpNorm_rpow_sum_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (htp : ENNReal.ofReal t ≤ p) :
    eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ ≤
      (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have hp : p / ENNReal.ofReal t * ENNReal.ofReal t = p :=
    ENNReal.div_mul_cancel ht0 ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p / ENNReal.ofReal t := by
    rwa [ENNReal.le_div_iff_mul_le (.inl ht0) (.inl ENNReal.ofReal_ne_top), one_mul]
  set F := fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)
  have hF : AEStronglyMeasurable F μ :=
    ((Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _)
      |>.aestronglyMeasurable
  -- The `t`-th power of the left side is the `L^{p / t}` norm of `∑ᵢ fᵢ ^ t`.
  have hpow (g : α → ℝ≥0∞) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x ↦ g x ^ t) (p / ENNReal.ofReal t) μ = eLpNorm g p μ ^ t := by
    simpa only [eNorm_eq_self, hp] using eLpNorm_eNorm_rpow g hg ht (p := p / ENNReal.ofReal t)
  have hsum : eLpNorm F p μ ^ t ≤ ∑ i ∈ s, eLpNorm (f i) p μ ^ t := by
    calc eLpNorm F p μ ^ t = eLpNorm (∑ i ∈ s, fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := by
          rw [← hpow F hF]
          congr 1
          ext x
          simp only [F, Finset.sum_apply, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
            ENNReal.rpow_one]
      _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := eLpNorm_sum_le hp1
      _ = ∑ i ∈ s, eLpNorm (f i) p μ ^ t :=
          sum_congr rfl fun i hi ↦ hpow _ (hf i hi).aestronglyMeasurable
  calc eLpNorm F p μ = (eLpNorm F p μ ^ t) ^ (1 / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
    _ ≤ _ := by gcongr

/-- **Minkowski's inequality in `Lᵖ(ℓᵗ)` above the diagonal.** For `p ≤ t < ∞`, the `ℓᵗ` norm of
the `Lᵖ` norms of finitely many functions is at most the `Lᵖ` norm of their pointwise `ℓᵗ` norm:
`(∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t) ≤ ‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ`. The measure need not be σ-finite. -/
theorem rpow_sum_eLpNorm_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hpt : p ≤ ENNReal.ofReal t) :
    (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) ≤
      eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [sum_congr rfl fun i hi ↦ by
      rw [eLpNorm_exponent_zero (hf i hi).aestronglyMeasurable, ENNReal.zero_rpow_of_pos ht],
      sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 ht)]
    exact zero_le
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpt
  set R := p.toReal
  have hR : 0 < R := ENNReal.toReal_pos hp0 hp
  have hRt : R ≤ t := ENNReal.toReal_le_of_le_ofReal ht.le hpt
  have hP : 1 ≤ t / R := (one_le_div hR).2 hRt
  -- Write every `Lᵖ` norm as the `1 / R`-th power of the integral of the `R`-th power.
  have hnorm (g : α → ℝ≥0∞) (hg : AEMeasurable g μ) :
      eLpNorm g p μ = (∫⁻ x, g x ^ R ∂μ) ^ (1 / R) := by
    simpa only [eNorm_eq_self] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable
  have hF : AEMeasurable (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) μ :=
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _
  have hmink := sum_Lp_lintegral_le s (f := fun i x ↦ f i x ^ R)
    (fun i hi ↦ (hf i hi).pow_const R) hP
  rw [hnorm _ hF]
  have hR0 := hR.ne'
  have ht0 := ht.ne'
  calc (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t)
      = ((∑ i ∈ s, (∫⁻ x, f i x ^ R ∂μ) ^ (t / R)) ^ (1 / (t / R))) ^ (1 / R) := by
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i hi ↦ by
          rw [hnorm _ (hf i hi), ← ENNReal.rpow_mul, one_div_mul_eq_div]]
        congr 1
        field_simp
    _ ≤ (∫⁻ x, (∑ i ∈ s, (f i x ^ R) ^ (t / R)) ^ (1 / (t / R)) ∂μ) ^ (1 / R) :=
        ENNReal.rpow_le_rpow hmink (by positivity)
    _ = (∫⁻ x, ((∑ i ∈ s, f i x ^ t) ^ (1 / t)) ^ R ∂μ) ^ (1 / R) := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, sum_congr rfl fun i _ ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hR0]]
        congr 1
        field_simp

end TauCeti
