/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Series of weighted product integrals

For a series of separated products times a bounded weight, the error after removing a
distinguished term is bounded by the weight bound, the integrated norms of the second factors and a
summable majorant of the integrated norms of the first factors. Each term is bounded by
`MeasureTheory.Integrable.integral_norm_mul_mul_prod_le`.

The motivating use is the product-integration and summation step in
`New.Exchange.norm_poincare_period_sub_le` in
`grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The code is adapted from TauCetiProject/TauCeti#50485 by sqrt-of-2.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The norm of the integral of a series of weighted separated products `F z * (k i z.1 * g i z.2)`,
minus the integral of the `i₀` term, is at most `B * V * ∑' i, a i`. Only the other terms need
second factors of integrated norm at most `V` and first factors of integrated norm bounded by the
summable majorant `a`. The weight, bounded by `B`, need not factor. The motivating case is
`g i = (A i).indicator 1` for slices `A i` of volume at most `V`. -/
theorem norm_integral_tsum_mul_mul_sub_integral_le {𝕜 X Y ι : Type*}
    [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
    [Countable ι] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (i₀ : ι) {k : ι → X → 𝕜} (hk : ∀ i, Integrable (k i) μ)
    {g : ι → Y → 𝕜} (hg : ∀ i, Integrable (g i) ν) {V : ℝ≥0}
    (hgV : ∀ i ≠ i₀, (∫ y, ‖g i y‖ ∂ν) ≤ V) {F : X × Y → 𝕜}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) {a : ({i₀}ᶜ : Set ι) → ℝ} (ha : Summable a)
    (hmajor : ∀ i : ({i₀}ᶜ : Set ι), (∫ x, ‖k i x‖ ∂μ) ≤ a i) :
    ‖(∫ z, (∑' i, F z * (k i z.1 * g i z.2)) ∂μ.prod ν) -
      ∫ z, F z * (k i₀ z.1 * g i₀ z.2) ∂μ.prod ν‖ ≤ (B : ℝ) * V * ∑' i, a i := by
  set f : ι → X × Y → 𝕜 := fun i z ↦ F z * (k i z.1 * g i z.2)
  have hf i : Integrable (f i) (μ.prod ν) := by
    have hP : Integrable (fun z : X × Y ↦ k i z.1 * g i z.2) (μ.prod ν) :=
      (hk i).op_fst_snd (op := (· * ·)) (continuous_fst.mul continuous_snd)
        ⟨1, fun x y ↦ by simpa only [one_mul] using norm_mul_le x y⟩ (hg i)
    refine (hP.norm.const_mul (B : ℝ)).mono' (hF.mul hP.aestronglyMeasurable) ?_
    filter_upwards [hB] with z hz
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hbound (i : ({i₀}ᶜ : Set ι)) :
      (∫ z, ‖f i z‖ ∂μ.prod ν) ≤ ((B : ℝ) * V) * a i := by
    calc
      _ ≤ (B : ℝ) * (∫ x, ‖k i x‖ ∂μ) * ∫ y, ‖g i y‖ ∂ν :=
        (hk i).integral_norm_mul_mul_prod_le (hg i) hB
      _ ≤ (B : ℝ) * a i * V :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hmajor i) B.coe_nonneg)
          (hgV i (mem_compl_singleton_iff.mp i.property)) (integral_nonneg fun _ ↦ norm_nonneg _)
          (mul_nonneg B.coe_nonneg ((integral_nonneg fun _ ↦ norm_nonneg _).trans (hmajor i)))
      _ = _ := by ring
  have hsTail : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ∫ z, ‖f i z‖ ∂μ.prod ν :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound (ha.mul_left _)
  exact (norm_integral_tsum_sub_integral_le i₀ hf hsTail).trans
    (by rw [← tsum_mul_left]; exact hsTail.tsum_le_tsum hbound (ha.mul_left _))

end TauCeti
