/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Errors of sums of integrated kernels

For almost everywhere strongly measurable kernels, the sum of the nonnegative integrals of
the termwise errors controls the change in a block of summed Bochner integrals.
A uniform row budget then bounds the sum of squared normalized block distances.

This generalizes the per-block comparison in `New.Filling.sum_norm_amplitudeSum_sub_cut_le`
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/Size.lean#L125).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.MeasureTheory

/-- The extended distance between two sums of integrals is bounded by the sum of the
integrated pointwise extended distances, with no summability assumption. -/
theorem edist_tsum_integral_le_tsum_lintegral_edist {α V I : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure α} {K L : I → α → V}
    (hK : ∀ i, AEStronglyMeasurable (K i) μ) (hL : ∀ i, AEStronglyMeasurable (L i) μ) :
    edist (∑' i, ∫ x, K i x ∂μ) (∑' i, ∫ x, L i x ∂μ) ≤
      ∑' i, ∫⁻ x, edist (K i x) (L i x) ∂μ := by
  by_cases hV : ¬ CompleteSpace V
  · simp [integral_of_not_completeSpace hV]
  let : CompleteSpace V := not_not.mp hV
  simp only [eDist_eq_eNorm_sub]
  by_cases hE : (∑' i, ∫⁻ x, ‖K i x - L i x‖ₑ ∂μ) = ∞
  · rw [hE]
    exact le_top
  have hterm (i : I) := enorm_integral_sub_integral_le_lintegral_enorm_sub ((hK i).sub (hL i))
  have he : Summable fun i ↦ (∫ x, K i x ∂μ) - ∫ x, L i x ∂μ :=
    .of_eNorm (ne_top_of_le_ne_top hE (tsum_le_tsum hterm))
  by_cases hk : Summable fun i ↦ ∫ x, K i x ∂μ
  · have hl : Summable fun i ↦ ∫ x, L i x ∂μ := by
      simpa only [sub_sub_cancel] using hk.sub he
    rw [← hk.tsum_sub hl]
    exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum hterm)
  · have hl : ¬ Summable (fun i ↦ ∫ x, L i x ∂μ) := fun hl ↦ hk <| by
      simpa only [sub_add_cancel] using he.add hl
    simp [tsum_eq_zero_of_not_summable hk, tsum_eq_zero_of_not_summable hl]

/-- If the sum of the integrated pointwise errors in each row `(c, s)` is at most `ε`,
then the sum of squared distances between the summed integrals, each divided by `ν` before
squaring, is at most `C.card * S.card * (ε / ν)^2`. No bound on the number of blocks in a row
is needed. -/
theorem sum_sq_dist_tsum_integral_div_le_card_mul {X A B J V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} {C : Finset A} {S : Finset B} {D : Finset J}
    {I : A → B → J → Type*} {K L : (c : A) → (s : B) → (d : J) → I c s d → X → V}
    {ν : ℝ} {ε : ℝ≥0}
    (hK : ∀ c ∈ C, ∀ s ∈ S, ∀ d ∈ D, ∀ i, AEStronglyMeasurable (K c s d i) μ)
    (hL : ∀ c ∈ C, ∀ s ∈ S, ∀ d ∈ D, ∀ i, AEStronglyMeasurable (L c s d i) μ)
    (herror : ∀ c ∈ C, ∀ s ∈ S, (∑ d ∈ D, ∑' i, ∫⁻ x, edist (K c s d i x) (L c s d i x) ∂μ) ≤
      ENNReal.ofReal (ε : ℝ)) :
    (∑ c ∈ C, ∑ s ∈ S, ∑ d ∈ D,
      (dist (∑' i, ∫ x, K c s d i x ∂μ) (∑' i, ∫ x, L c s d i x ∂μ) / ν) ^ 2) ≤
      (C.card : ℝ) * S.card * ((ε : ℝ) / ν) ^ 2 := by
  let F (c : A) (s : B) (d : J) :=
    dist (∑' i, ∫ x, K c s d i x ∂μ) (∑' i, ∫ x, L c s d i x ∂μ)
  have hsq (c : A) (hc : c ∈ C) (s : B) (hs : s ∈ S) :
      ∑ d ∈ D, (F c s d / ν) ^ 2 ≤ ((ε : ℝ) / ν) ^ 2 := by
    have hrow : ∑ d ∈ D, F c s d ≤ (ε : ℝ) := by
      rw [← ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ dist_nonneg)]
      simp only [← edist_dist]
      exact (Finset.sum_le_sum fun d hd ↦ edist_tsum_integral_le_tsum_lintegral_edist
        (hK c hc s hs d hd) (hL c hc s hs d hd)).trans (herror c hc s hs)
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      ((Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ dist_nonneg).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) hrow 2)) (sq_nonneg ν)
  calc
    _ ≤ ∑ _c ∈ C, ∑ _s ∈ S, ((ε : ℝ) / ν) ^ 2 :=
      Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun s hs ↦ hsq c hc s hs
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end TauCeti.MeasureTheory
