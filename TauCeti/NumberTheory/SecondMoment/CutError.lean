/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.BlockError

/-!
# Second-moment error from a row integral budget

An assumed bound on the total integrated kernel error in each row controls the normalized
second moment of the errors in the blocks of summed integrals. The estimate needs no count
of the blocks per row or of the terms within a block. This is the transfer needed when
replacing Bessel kernels by their cut versions.

The estimate adapts `New.Filling.secondMoment_sub_cut_le`, using a generalization of the
comparison in `New.Filling.sum_norm_amplitudeSum_sub_cut_le`, both from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/Size.lean#L125-L214).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SecondMoment

/-- If the sum of the integrated pointwise errors over each row `(c, s)` is at most
`|ν| / (2 b^n)`, the sum of the squared distances between the block integrals, normalized
by dividing each distance by `ν` before squaring, is at most `H / b^40`. Here `n ≥ 40`,
`C` has at most `H` elements, and `S` has at most `b^n` elements. -/
theorem sum_sq_dist_tsum_integral_div_le {X A B J V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} {C : Finset A} {S : Finset B} {D : Finset J}
    {I : A → B → J → Type*} {K L : (c : A) → (s : B) → (d : J) → I c s d → X → V}
    {ν H : ℝ} {b n : ℕ} (hn : 40 ≤ n) (hS : (S.card : ℝ) ≤ (b : ℝ) ^ n)
    (hC : (C.card : ℝ) ≤ H)
    (hK : ∀ c ∈ C, ∀ s ∈ S, ∀ d ∈ D, ∀ i, AEStronglyMeasurable (K c s d i) μ)
    (hL : ∀ c ∈ C, ∀ s ∈ S, ∀ d ∈ D, ∀ i, AEStronglyMeasurable (L c s d i) μ)
    (herror : ∀ c ∈ C, ∀ s ∈ S, (∑ d ∈ D, ∑' i, ∫⁻ x, edist (K c s d i x) (L c s d i x) ∂μ) ≤
      ENNReal.ofReal (|ν| / (2 * (b : ℝ) ^ n))) :
    (∑ c ∈ C, ∑ s ∈ S, ∑ d ∈ D,
      (dist (∑' i, ∫ x, K c s d i x ∂μ) (∑' i, ∫ x, L c s d i x ∂μ) / ν) ^ 2) ≤
      H / (b : ℝ) ^ 40 := by
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hC
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · simp [zero_pow (by omega : n ≠ 0), Nat.cast_nonpos] at hS
    simp [hS]
  by_cases hν : ν = 0
  · simpa [hν] using (by positivity : 0 ≤ H / (b : ℝ) ^ 40)
  have hp : 0 < (b : ℝ) ^ n := by positivity
  have hε : 0 ≤ |ν| / (2 * (b : ℝ) ^ n) := by positivity
  have hscale : ((|ν| / (2 * (b : ℝ) ^ n)) / ν) ^ 2 = (((b : ℝ) ^ n)⁻¹ / 2) ^ 2 := by
    simp only [div_pow, sq_abs]
    field_simp
  calc
    _ ≤ (C.card : ℝ) * S.card * (((b : ℝ) ^ n)⁻¹ / 2) ^ 2 := by
      simpa only [Real.coe_toNNReal _ hε, hscale] using
        MeasureTheory.sum_sq_dist_tsum_integral_div_le_card_mul (ν := ν)
          (ε := (|ν| / (2 * (b : ℝ) ^ n)).toNNReal) hK hL
          (by simpa only [Real.coe_toNNReal _ hε] using herror)
    _ ≤ H * (b : ℝ) ^ n * (((b : ℝ) ^ n)⁻¹ / 2) ^ 2 := by gcongr
    _ = H * ((b : ℝ) ^ n)⁻¹ / 4 := by field_simp; ring
    _ ≤ H * ((b : ℝ) ^ n)⁻¹ := by linarith [mul_nonneg hH (inv_nonneg.mpr hp.le)]
    _ ≤ H / (b : ℝ) ^ 40 := by
      rw [div_eq_mul_inv]
      have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hb₁ hn)) hH

end TauCeti.SecondMoment
