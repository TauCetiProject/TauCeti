/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Bailey.Transformation
public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Nonvanishing
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The infinite Bailey transformation

For a Bailey pair, geometric weighting transfers absolute summability from the first
sequence to the second. This allows both finite expressions for the transformed second
sequence to be evaluated at infinity. The resulting identity relates two q-series
without requiring separate convergence hypotheses on the second sequence.

Reference: G. E. Andrews, *The fifth and seventh order mock theta functions* (1986),
Bailey's lemma, (2.3)–(2.6), pp. 114–115.
-/

public section

open Finset Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a q t : 𝕜}
  {α β : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜ˣ}

local notation "P" z:max => (∏' k : ℕ, (1 - (z) * q ^ k))

/-- For a Bailey pair, absolute summability of the geometrically weighted first
sequence implies the corresponding bound for the second sequence. -/
theorem summable_norm_baileyPair_mul_pow (u : BaileyUnits a q) (h : (α, β) ∈ baileyPair u)
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hα : Summable fun n ↦ ‖α n * t ^ n‖) :
    Summable fun n ↦ ‖β n * t ^ n‖ := by
  have hs := tendsto_inv_qPochhammer_units hq u.coe_shifted
  obtain ⟨B, hB⟩ := (tendsto_inv_qPochhammer_units hq u.coe_base).norm.bddAbove_range
  obtain ⟨C, hC⟩ := hs.norm.bddAbove_range
  have hg := summable_norm_geometric_of_norm_lt_one ht
  have hconv := summable_sum_mul_range_of_summable_norm'
    (by simpa using hα : Summable fun n ↦ ‖‖α n * t ^ n‖‖) hα
    (by simpa using hg : Summable fun n ↦ ‖‖t ^ n‖‖) hg
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) ?_ (hconv.mul_right (B * C))
  intro n
  rw [(mem_baileyPair_iff_forall u).mp h n, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
  have hrn : r + (n - r) = n := Nat.add_sub_of_le (mem_range_succ_iff.mp hr)
  have he : t ^ n = t ^ r * t ^ (n - r) := by rw [← pow_add, hrn]
  have hb : ‖(↑((u.base (n - r))⁻¹) : 𝕜)‖ ≤ B := hB ⟨_, rfl⟩
  have hc : ‖(↑((u.shifted (n + r))⁻¹) : 𝕜)‖ ≤ C := hC ⟨_, rfl⟩
  rw [he, mul_inv, Units.val_mul]
  simp only [norm_mul]
  have hbc := mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb)
  exact le_trans (le_of_eq (by ring :
    _ = ‖α r‖ * ‖t ^ r‖ * ‖t ^ (n - r)‖ * (_ * _)))
    (mul_le_mul_of_nonneg_left hbc (by positivity))

-- Both finite formulas have the same reciprocal base factor. The remaining factor
-- is evaluated at n + j in the Bailey relation and at n - j in the transformed sum.
private theorem tendsto_bailey_sum (u : BaileyUnits a q) (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n‖) {y : ℕ → 𝕜} {c : 𝕜} (hy : Tendsto y atTop (𝓝 c))
    {i : ℕ → ℕ → ℕ} (hi : ∀ j, Tendsto (fun n ↦ i n j) atTop atTop) :
    Tendsto (fun n ↦ ∑ j ∈ range (n + 1), α j * ↑((u.base (n - j))⁻¹) * y (i n j))
      atTop (𝓝 ((∑' j, α j) * (P q)⁻¹ * c)) := by
  let f (n j : ℕ) := if j ≤ n then α j * ↑((u.base (n - j))⁻¹) * y (i n j) else 0
  have he (n : ℕ) : ∑' j, f n j =
      ∑ j ∈ range (n + 1), α j * ↑((u.base (n - j))⁻¹) * y (i n j) := by
    rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by
      simp only [mem_range_succ_iff] at hj
      exact ite_eq_right hj)]
    exact sum_congr rfl fun j hj ↦ ite_eq_left (mem_range_succ_iff.mp hj)
  simp_rw [← he, ← tsum_mul_right]
  obtain ⟨B, hB⟩ := (tendsto_inv_qPochhammer_units hq u.coe_base).norm.bddAbove_range
  obtain ⟨C, hC⟩ := hy.norm.bddAbove_range
  refine tendsto_tsum_of_dominated_convergence ((hα.mul_right B).mul_right C) ?_ ?_
  · intro j
    have hb := (tendsto_inv_qPochhammer_units hq u.coe_base).comp (tendsto_sub_atTop_nat j)
    refine ((tendsto_const_nhds.mul hb).mul (hy.comp (hi j))).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn using (ite_eq_left hn).symm
  · have hb : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, rfl⟩)
    have hc : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
    refine Eventually.of_forall fun n j ↦ ?_
    dsimp only [f]
    split
    · rw [norm_mul, norm_mul]
      gcongr
      · exact hB ⟨_, rfl⟩
      · exact hC ⟨_, rfl⟩
    · rw [norm_zero]
      positivity

/-- The second sequence of a Bailey pair tends to the sum of the first divided
by the two infinite denominator products whenever the first is absolutely summable. -/
theorem tendsto_baileyPair_snd (u : BaileyUnits a q) (h : (α, β) ∈ baileyPair u)
    (hq : ‖q‖ < 1) (hα : Summable fun n ↦ ‖α n‖) :
    Tendsto β atTop (𝓝 ((∑' j, α j) * (P q)⁻¹ * (P (a * q))⁻¹)) := by
  have hs := tendsto_inv_qPochhammer_units hq u.coe_shifted
  refine (tendsto_bailey_sum u hq hα hs (i := (· + ·)) tendsto_add_atTop_nat).congr ?_
  intro n
  rw [(mem_baileyPair_iff_forall u).mp h n]
  simp only [mul_inv, Units.val_mul, mul_assoc]

local notation "D" => (P (a * q * Units.val (ρ₁⁻¹)) * P (a * q * Units.val (ρ₂⁻¹)))
local notation "T" => (baileyStepRatio a q ρ₁ ρ₂)
local notation "W" n:max =>
  (qPochhammer (ρ₁ : 𝕜) q n * qPochhammer (ρ₂ : 𝕜) q n * T ^ n)

private theorem BaileyStepUnits.denom_ne_zero (v : BaileyStepUnits a q ρ₁ ρ₂)
    (hq : ‖q‖ < 1) : D ≠ 0 := by
  have h (n : ℕ) := (v.denom n).ne_zero
  simp only [v.coe_denom, mul_ne_zero_iff] at h
  exact mul_ne_zero ((tprod_one_sub_mul_pow_ne_zero_iff hq _).2 fun n ↦ (h n).1)
    ((tprod_one_sub_mul_pow_ne_zero_iff hq _).2 fun n ↦ (h n).2)

private theorem BaileyStepUnits.tendsto_denom_inv (v : BaileyStepUnits a q ρ₁ ρ₂)
    (hq : ‖q‖ < 1) :
    Tendsto (fun n ↦ ↑((v.denom n)⁻¹) : ℕ → 𝕜) atTop (𝓝 D⁻¹) := by
  simp only [Units.val_inv_eq_inv_val (v.denom _), v.coe_denom]
  exact ((tendsto_qPochhammer_atTop hq _).mul
    (tendsto_qPochhammer_atTop hq _)).inv₀ (v.denom_ne_zero hq)

private theorem summable_norm_bailey_weight (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖α n * W n‖ := by
  have hp := (tendsto_qPochhammer_atTop hq (ρ₁ : 𝕜)).mul
    (tendsto_qPochhammer_atTop hq (ρ₂ : 𝕜))
  rw [← Nat.cofinite_eq_atTop] at hp
  simpa only [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_assoc, mul_comm, mul_left_comm]
    using (Summable.mul_tendsto_const (f := fun n ↦ ‖α n * T ^ n‖)
      (by simpa using hα) hp.norm)

/-- Absolute convergence on the transformed alpha side of Bailey's lemma. -/
theorem summable_norm_baileyStepAlpha (v : BaileyStepUnits a q ρ₁ ρ₂) (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖baileyStepAlpha v α n‖ := by
  have hd := v.tendsto_denom_inv hq
  rw [← Nat.cofinite_eq_atTop] at hd
  simp only [baileyStepAlpha_apply, norm_mul]
  simpa only [norm_mul] using (Summable.mul_tendsto_const (f := fun n ↦ ‖α n * W n‖)
    (by simpa using summable_norm_bailey_weight hq hα) hd.norm)

private theorem tendsto_baileyStepBeta (u : BaileyUnits a q) (v : BaileyStepUnits a q ρ₁ ρ₂)
    (hq : ‖q‖ < 1) (hβ : Summable fun n ↦ ‖β n * W n‖) :
    Tendsto (baileyStepBeta u v β) atTop
      (𝓝 ((∑' j, β j * W j) * (P q)⁻¹ * P T * D⁻¹)) := by
  have hs := tendsto_bailey_sum u hq hβ (tendsto_qPochhammer_atTop hq T)
    (i := (· - ·)) tendsto_sub_atTop_nat
  refine (hs.mul (v.tendsto_denom_inv hq)).congr ?_
  intro n
  rw [sum_mul, baileyStepBeta_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv, Units.val_mul]
  ring

/-- Absolute convergence of the weighted beta series in the infinite Bailey transformation.
Only the original pair needs unit denominators for this bound. -/
theorem summable_norm_baileyPair_mul_baileyStepWeight (u : BaileyUnits a q)
    (h : (α, β) ∈ baileyPair u) (hq : ‖q‖ < 1) (ht : ‖T‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖β n * W n‖ :=
  summable_norm_bailey_weight hq (summable_norm_baileyPair_mul_pow u h hq ht hα)

/-- **Infinite Bailey transformation.** For a Bailey pair and two unit parameters
with step ratio of norm less than one, the weighted beta series sums to the
product quotient times the transformed alpha series. The latter converges absolutely
by `summable_norm_baileyStepAlpha`. -/
theorem hasSum_baileyPair_mul_baileyStepWeight (u : BaileyUnits a q)
    (v : BaileyStepUnits a q ρ₁ ρ₂) (h : (α, β) ∈ baileyPair u)
    (hq : ‖q‖ < 1) (ht : ‖T‖ < 1) (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    HasSum (fun n ↦ β n * W n) (D / (P (a * q) * P T) * ∑' n, baileyStepAlpha v α n) := by
  have hβ := summable_norm_baileyPair_mul_baileyStepWeight u h hq ht hα
  have he := tendsto_nhds_unique (tendsto_baileyStepBeta u v hq hβ)
    (tendsto_baileyPair_snd u (mem_baileyPair_baileyStepAlpha_baileyStepBeta u v h)
      hq (summable_norm_baileyStepAlpha v hq hα))
  have hq' := (tprod_one_sub_mul_pow_ne_zero_iff hq q).2
    (qPochhammer_ne_zero_of_norm_lt_one hq hq.le)
  have ht' := (tprod_one_sub_mul_pow_ne_zero_iff hq T).2
    (qPochhammer_ne_zero_of_norm_lt_one ht hq.le)
  have hd := v.denom_ne_zero hq
  rw [hβ.of_norm.hasSum_iff]
  -- Keep the infinite products atomic while clearing the three nonzero factors.
  generalize P q = b at hq' he
  generalize P T = t at ht' he ⊢
  generalize D = d at hd he ⊢
  field_simp at he ⊢
  linear_combination he

end TauCeti
