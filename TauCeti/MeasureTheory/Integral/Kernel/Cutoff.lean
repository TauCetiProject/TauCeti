/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import TauCeti.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Pi

/-!
# Cutting product kernels with polynomial decay

A cutoff in every coordinate of both arguments discards the whole kernel as soon as one
coordinate leaves its length sublevel set. Of the `3n` powers of decay, `2n` pay for the
cutoff and `n` remain in the second argument. A uniform sum bound for the translates of this
remaining weight then controls the integrated error.

The estimate with three powers of the scaled length follows the argument of
`New.Filling.enorm_besselKernel_sub_cut_le` and
`New.Filling.tsum_lintegral_enorm_besselKernel_sub_cut_le` in
`grh/src/New/Spanning/Unfolding/AmplitudeSums.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace TauCeti

/-- If a kernel is dominated by products of local envelopes with three powers of decay, cutting
both arguments at length `b` gains `(max 1 b) ^ (-2 * n)` in the discrepancy. The estimate retains
`n` powers of decay in the second argument; there the local majorants are replaced by their
uniform bounds. -/
theorem eNorm_sub_indicator_le_of_prod_decay {ι : Type*} [Fintype ι] {X : ι → Type*}
    {E : Type*} [SeminormedAddCommGroup E] (K : (∀ i, X i) × (∀ i, X i) → E)
    {L : ∀ i, X i → ℝ≥0} {u w : ∀ i, X i → ℝ≥0∞} {A : ι → ℝ≥0∞}
    (b : ℝ≥0) (n : ℕ) (hL : ∀ i x, 1 ≤ L i x)
    (hw : ∀ i x, (L i x : ℝ≥0∞) ^ (3 * n) * u i x ≤ w i x)
    (hA : ∀ i x, w i x ≤ A i) {y z : ∀ i, X i}
    (hK : ‖K (y, z)‖ₑ ≤ (∏ i, u i (y i)) * ∏ i, u i (z i)) :
    let S := pi univ (fun i ↦ {x | L i x ≤ b})
    ‖K (y, z) - (S ×ˢ S).indicator K (y, z)‖ₑ ≤
      (((max 1 b : ℝ≥0) : ℝ≥0∞) ^ (2 * n))⁻¹ * (∏ i, w i (y i)) * (∏ i, A i) *
        ((↑(∏ i, L i (z i)) : ℝ≥0∞) ^ n)⁻¹ := by
  dsimp only
  let S := pi univ (fun i ↦ {x | L i x ≤ b})
  by_cases hcut : (y, z) ∈ S ×ˢ S
  · dsimp only [S] at hcut
    simp only [indicator_of_mem hcut, sub_self, eNorm_zero, zero_le]
  rw [indicator_of_notMem hcut, sub_zero]
  let P (v : ∀ i, X i) : ℝ≥0 := ∏ i, L i (v i)
  have hP (v : ∀ i, X i) : 1 ≤ P v := Finset.one_le_prod fun i _ ↦ hL i _
  have hout (v : ∀ i, X i) (hv : v ∉ S) : b ≤ P v := by
    simp only [S, mem_pi, mem_univ, true_implies, mem_ofPred_eq, not_forall, not_le] at hv
    obtain ⟨i, hi⟩ := hv
    exact hi.le.trans (Finset.single_le_prod (fun j _ ↦ hL j _) (Finset.mem_univ i))
  have hfar : max 1 b ≤ P y * P z := by
    refine max_le (one_le_mul (hP y) (hP z)) ?_
    simp only [mem_prod, not_and_or] at hcut
    rcases hcut with hy | hz
    · exact (hout y hy).trans (le_mul_of_one_le_right' (hP z))
    · exact (hout z hz).trans (le_mul_of_one_le_left' (hP y))
  have hpow (v : ∀ i, X i) : (1 : ℝ≥0∞) ≤ P v := by exact_mod_cast hP v
  let B : ℝ≥0∞ := (max 1 b : ℝ≥0)
  have hgain : B ^ (2 * n) * (P z : ℝ≥0∞) ^ n ≤
      (P y : ℝ≥0∞) ^ (3 * n) * (P z : ℝ≥0∞) ^ (3 * n) := by
    have hfar' : B ≤ (P y : ℝ≥0∞) * (P z : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.mpr hfar
    calc
      _ ≤ ((P y : ℝ≥0∞) * (P z : ℝ≥0∞)) ^ (2 * n) * (P z : ℝ≥0∞) ^ n := by gcongr
      _ = (P y : ℝ≥0∞) ^ (2 * n) * (P z : ℝ≥0∞) ^ (3 * n) := by
        have he : 2 * n + n = 3 * n := by omega
        rw [mul_pow, mul_assoc, ← pow_add, he]
      _ ≤ _ := by
        have he : 2 * n ≤ 3 * n := by omega
        exact mul_le_mul_left (pow_le_pow_right' (hpow y) he) _
  have hprod (v : ∀ i, X i) : (P v : ℝ≥0∞) ^ (3 * n) * (∏ i, u i (v i)) ≤
      ∏ i, w i (v i) := by
    simp only [P, ENNReal.ofNNReal_finsetProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ ↦ hw i _
  have hbound : (B ^ (2 * n) * (P z : ℝ≥0∞) ^ n) * ‖K (y, z)‖ₑ ≤
      (∏ i, w i (y i)) * ∏ i, A i := calc
    _ ≤ ((P y : ℝ≥0∞) ^ (3 * n) * (P z : ℝ≥0∞) ^ (3 * n)) *
        ((∏ i, u i (y i)) * ∏ i, u i (z i)) := mul_le_mul' hgain hK
    _ ≤ _ := by
      rw [mul_mul_mul_comm]
      exact mul_le_mul' (hprod y) ((hprod z).trans (Finset.prod_le_prod fun i _ ↦ hA i _))
  have hz₀ : (P z : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le (hpow z)).ne'
  have hB₀ : B ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have h := (ENNReal.mul_le_iff_le_inv
    (mul_ne_zero (pow_ne_zero _ hB₀) (pow_ne_zero _ hz₀))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top))).mp hbound
  rw [ENNReal.mul_inv (.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    (.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))] at h
  simpa only [P, mul_assoc, mul_left_comm, mul_comm] using h

/-- A uniform packing bound on the remaining negative power of the length lets the cutoff error
be integrated and summed over a family of translates. The bound is the cutoff gain
times the packing bound, the product of the uniform local envelope bounds, and the weighted
integral of the local majorants in the first argument. -/
theorem tsum_lintegral_eNorm_sub_indicator_le_of_prod_decay {ι J : Type*} [Fintype ι]
    {X : ι → Type*} [MeasurableSpace (∀ i, X i)] {E : Type*} [SeminormedAddCommGroup E]
    (μ : Measure (∀ i, X i)) (K : (∀ i, X i) × (∀ i, X i) → E) (z : J → (∀ i, X i) → ∀ i, X i)
    (β : (∀ i, X i) → ℝ≥0∞) (γ : J → (∀ i, X i) → ℝ≥0∞)
    {L : ∀ i, X i → ℝ≥0} {u w : ∀ i, X i → ℝ≥0∞} {A : ι → ℝ≥0} {P : ℝ≥0}
    (b : ℝ≥0) (n : ℕ) (hL : ∀ i x, 1 ≤ L i x)
    (hw : ∀ i x, (L i x : ℝ≥0∞) ^ (3 * n) * u i x ≤ w i x)
    (hA : ∀ i x, w i x ≤ (A i : ℝ≥0∞))
    (hK : ∀ j, ∀ᵐ y ∂μ, ‖K (y, z j y)‖ₑ ≤ (∏ i, u i (y i)) * ∏ i, u i (z j y i))
    (hpack : ∀ᵐ y ∂μ, ∑' j, γ j y * ((↑(∏ i, L i (z j y i)) : ℝ≥0∞) ^ n)⁻¹ ≤ P) :
    let S := pi univ (fun i ↦ {x | L i x ≤ b})
    ∑' j, ∫⁻ y, β y * γ j y * ‖K (y, z j y) - (S ×ˢ S).indicator K (y, z j y)‖ₑ ∂μ ≤
      ((((max 1 b : ℝ≥0) : ℝ≥0∞) ^ (2 * n))⁻¹ * (↑(∏ i, A i) : ℝ≥0∞)) * P *
        ∫⁻ y, β y * ∏ i, w i (y i) ∂μ := by
  let S := pi univ (fun i ↦ {x | L i x ≤ b})
  let C : ℝ≥0∞ := (((max 1 b : ℝ≥0) : ℝ≥0∞) ^ (2 * n))⁻¹ * (↑(∏ i, A i) : ℝ≥0∞)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr
      (zero_lt_one.trans_le (le_max_left _ _)).ne'))) ENNReal.coe_ne_top
  let U (y : ∀ i, X i) := β y * ∏ i, w i (y i)
  let V (j : J) (y : ∀ i, X i) := γ j y * ((↑(∏ i, L i (z j y i)) : ℝ≥0∞) ^ n)⁻¹
  calc
    _ ≤ ∑' j, ∫⁻ y, C * (U y * V j y) ∂μ := by
      refine tsum_le_tsum fun j ↦ lintegral_mono_ae ?_
      filter_upwards [hK j] with y hy
      have h := mul_le_mul_left (eNorm_sub_indicator_le_of_prod_decay K b n hL hw hA hy)
        (β y * γ j y)
      simpa only [C, S, U, V, ENNReal.ofNNReal_finsetProd, mul_assoc, mul_left_comm, mul_comm]
        using h
    _ ≤ ∫⁻ y, C * (U y * ∑' j, V j y) ∂μ := by
      simpa only [ENNReal.tsum_mul_left] using
        (μ.tsum_lintegral_le fun j y ↦ C * (U y * V j y))
    _ = C * ∫⁻ y, U y * ∑' j, V j y ∂μ := lintegral_const_mul' _ _ hC
    _ ≤ C * ∫⁻ y, U y * P ∂μ := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) C
      filter_upwards [hpack] with y hy using mul_le_mul_right hy _
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      simp only [C, U, mul_assoc, mul_left_comm, mul_comm]

end TauCeti
