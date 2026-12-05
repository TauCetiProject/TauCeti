/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cesàro means

For a convergent sequence `a : ℕ → E` in a real normed space, the discrete Cesàro theorem
(`Filter.Tendsto.cesaro_smul`) extends immediately to the real-cutoff average
`x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n` (`TauCeti.tendsto_inv_smul_sum_Icc_floor`) by asymptotic
equivalence `⌊x⌋₊ ~ x`.

Conversely, if the Cesàro means `n⁻¹ • ∑_{i < n} u i` of a sequence converge, the terms grow
sublinearly: `n⁻¹ • u n → 0` (`TauCeti.tendsto_inv_smul_of_cesaro`), since `u n` is the difference
of consecutive partial sums. With `Filter.Tendsto.partialSups_div` this shows that the largest of
the first `n` terms is `o(n)`, which is how the maxima of a stationary sequence are controlled by
the ergodic theorem.

More generally, averages weighted by the increments of a monotone scale `b` tending to infinity,
`(b n)⁻¹ • ∑_{i < n} (b (i + 1) - b i) • u i`, converge to the limit of `u`
(`TauCeti.tendsto_inv_smul_sum_range_sub_smul`); for `b n = n` these are the Cesàro means. This is
the averaging step in the proof of Kronecker's lemma.

## Main results

* `TauCeti.tendsto_inv_smul_sum_Icc_floor`: real-cutoff Cesàro mean for convergent sequences.
* `TauCeti.tendsto_inv_smul_of_cesaro`: the terms of a Cesàro convergent sequence are `o(n)`.
* `TauCeti.tendsto_inv_smul_sum_range_sub_smul`: averages weighted by the increments of a monotone
  scale tending to infinity converge to the limit.
-/

public section

open Asymptotics Filter Finset Topology

namespace TauCeti

/-- A sequence in a normed space converging to `l` has real-cutoff Cesàro mean
`x⁻¹ • ∑ n ∈ Icc 1 ⌊x⌋₊, a n → l`. -/
theorem tendsto_inv_smul_sum_Icc_floor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {l : E} (ha : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun x : ℝ ↦ x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 l) := by
  have hces' : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)⁻¹ • ∑ n ∈ Finset.range ⌊x⌋₊, a (n + 1))
      atTop (𝓝 l) :=
    (ha.comp (tendsto_add_atTop_nat 1)).cesaro_smul.comp tendsto_nat_floor_atTop
  have hces : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
      atTop (𝓝 l) := by
    simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      add_comm 1] using hces'
  exact ((Asymptotics.isEquivalent_nat_floor (R := ℝ)).inv.smul
    Asymptotics.IsEquivalent.refl).tendsto_nhds hces

/-- **The terms of a Cesàro convergent sequence are sublinear.** If the Cesàro means
`n⁻¹ • ∑_{i < n} u i` converge, then `n⁻¹ • u n → 0`. -/
theorem tendsto_inv_smul_of_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : E}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, u i) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u n) atTop (𝓝 0) := by
  -- `n⁻¹ • u n = (1 + n⁻¹) • (n + 1)⁻¹ • ∑_{i < n + 1} u i - n⁻¹ • ∑_{i < n} u i` for `n ≠ 0`.
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat).smul
    (hc.comp (tendsto_add_atTop_nat 1))).sub hc
  rw [add_zero, one_smul, sub_self] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hinv : (1 + (n : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
  simp only [Function.comp_apply, smul_smul, hinv, sum_range_succ, smul_add,
    add_sub_cancel_left]

/-- Weighted Cesàro means: if a scale `b` is monotone and tends to infinity and `u` tends to `l`,
then so do the averages of `u` weighted by the increments of `b`:
`(b n)⁻¹ • ∑ i < n, (b (i + 1) - b i) • u i → l`. For `b n = n` these are the Cesàro means of
`Filter.Tendsto.cesaro_smul`. -/
theorem tendsto_inv_smul_sum_range_sub_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {b : ℕ → ℝ} {l : E} (hb : Monotone b)
    (hb_top : Tendsto b atTop atTop) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n ↦ (b n)⁻¹ • ∑ i ∈ range n, (b (i + 1) - b i) • u i) atTop (𝓝 l) := by
  -- The weights `g i` are nonnegative and sum to `b n - b 0`.
  set g : ℕ → ℝ := fun i ↦ b (i + 1) - b i
  have hg : 0 ≤ g := fun i ↦ sub_nonneg.2 (hb i.le_succ)
  have hg_sum (n : ℕ) : ∑ i ∈ range n, g i = b n - b 0 := sum_range_sub b n
  -- The deviations `u i - l` average to zero against the weights.
  have hdev : Tendsto (fun n ↦ (b n)⁻¹ • ∑ i ∈ range n, g i • (u i - l)) atTop (𝓝 0) := by
    have hsmall : (fun i ↦ g i * ‖u i - l‖) =o[atTop] g := by
      simpa using (isBigO_refl g atTop).mul_isLittleO
        ((isLittleO_one_iff ℝ).2 (tendsto_iff_norm_sub_tendsto_zero.1 hu))
    have hsum_top : Tendsto (fun n ↦ ∑ i ∈ range n, g i) atTop atTop := by
      simpa only [hg_sum, sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-b 0) hb_top
    have hsum_le : (fun n ↦ ∑ i ∈ range n, g i) =O[atTop] b := by
      simp only [hg_sum]
      exact (isBigO_refl b atTop).sub (isLittleO_const_left.2
        (Or.inr (tendsto_norm_atTop_atTop.comp hb_top))).isBigO
    refine (IsBigO.trans_isLittleO ?_
      ((hsmall.sum_range hg hsum_top).trans_isBigO hsum_le)).tendsto_inv_smul_nhds_zero
    refine isBigO_of_le _ fun n ↦ (norm_sum_le _ _).trans ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hg i) (norm_nonneg _))]
    exact sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hg i)]
  -- The total weight `b n - b 0` is asymptotic to `b n`.
  have hmass : Tendsto (fun n ↦ (b n)⁻¹ * (b n - b 0)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ 1 - b 0 * (b n)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hb_top).const_mul (b 0))
    refine h0.congr' ?_
    filter_upwards [hb_top.eventually_gt_atTop 0] with n hn
    simp [mul_sub, inv_mul_cancel₀ hn.ne', mul_comm]
  have hlim := hdev.add (hmass.smul_const l)
  simp only [zero_add, one_smul] at hlim
  refine hlim.congr fun n ↦ ?_
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hg_sum, mul_smul]
  abel

end TauCeti
