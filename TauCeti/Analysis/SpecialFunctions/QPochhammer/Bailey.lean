/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Bailey.Transformation
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The infinite Bailey transformation

For a Bailey pair with `‖q‖ < 1` and a weight `‖t‖ < 1`, absolute summability of
`α n * t ^ n` implies that of `β n * t ^ n` in a normed commutative ring with
multiplicative norm and `‖1‖ = 1`. When `t` is the step ratio for two unit parameters
with unit denominator products, the same hypotheses give absolute convergence of
both series in the infinite Bailey transformation. Over a complete normed field,
the identity follows by taking limits in the finite transformation.

Reference: G. E. Andrews, *The fifth and seventh order mock theta functions* (1986),
Bailey's lemma, (2.3)–(2.6), pp. 114–115.
-/

public section

open Finset Filter Topology

namespace TauCeti

section NormedCommRing

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [NormMulClass R]
  {a q t : R} {α β : ℕ → R} {ρ₁ ρ₂ : Rˣ}

local notation "P" z:max => (∏' k : ℕ, (1 - (z) * q ^ k))

local notation "D" => (P (a * q * Units.val (ρ₁⁻¹)) * P (a * q * Units.val (ρ₂⁻¹)))
local notation "T" => (baileyStepRatio a q ρ₁ ρ₂)
local notation "W" n:max =>
  (qPochhammer (ρ₁ : R) q n * qPochhammer (ρ₂ : R) q n * T ^ n)

private theorem bddAbove_norm_inv_units {z : R} (hq : ‖q‖ < 1) {u : ℕ → Rˣ}
    (hu : ∀ n, (u n : R) = qPochhammer z q n) :
    BddAbove (Set.range fun n ↦ ‖(↑((u n)⁻¹) : R)‖) := by
  have : Nontrivial R := NormOneClass.nontrivial
  have hinv (n : ℕ) : ‖(↑((u n)⁻¹) : R)‖ = ‖(u n : R)‖⁻¹ := map_units_inv normHom (u n)
  simp only [hinv, hu]
  refine ((tendsto_norm_qPochhammer_atTop hq z).inv₀
    (tprod_norm_one_sub_mul_pow_ne_zero hq fun n ↦ ?_)).bddAbove_range
  rw [← hu]
  exact (u n).ne_zero

/-- For a Bailey pair with `‖q‖ < 1` and `‖t‖ < 1`, absolute summability of
`α n * t ^ n` implies absolute summability of `β n * t ^ n`. -/
theorem summable_norm_baileyPair_mul_pow (u : BaileyUnits a q) (h : (α, β) ∈ baileyPair u)
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hα : Summable fun n ↦ ‖α n * t ^ n‖) :
    Summable fun n ↦ ‖β n * t ^ n‖ := by
  obtain ⟨B, hB⟩ := bddAbove_norm_inv_units hq u.coe_base
  obtain ⟨C, hC⟩ := bddAbove_norm_inv_units hq u.coe_shifted
  have hg := summable_norm_geometric_of_norm_lt_one ht
  have hconv := summable_sum_mul_range_of_summable_norm'
    (by simpa using hα : Summable fun n ↦ ‖‖α n * t ^ n‖‖) hα
    (by simpa using hg : Summable fun n ↦ ‖‖t ^ n‖‖) hg
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) ?_ (hconv.mul_right (B * C))
  intro n
  rw [(mem_baileyPair_iff_forall u).mp h n, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
  have he := (pow_mul_pow_sub t (mem_range_succ_iff.mp hr)).symm
  have hb : ‖(↑((u.base (n - r))⁻¹) : R)‖ ≤ B := hB ⟨_, rfl⟩
  have hc : ‖(↑((u.shifted (n + r))⁻¹) : R)‖ ≤ C := hC ⟨_, rfl⟩
  rw [he, mul_inv, Units.val_mul]
  simp only [norm_mul]
  have hbc := mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb)
  exact le_trans (le_of_eq (by ring :
    _ = ‖α r‖ * ‖t ^ r‖ * ‖t ^ (n - r)‖ * (_ * _)))
    (mul_le_mul_of_nonneg_left hbc (by positivity))

private theorem BaileyStepUnits.denom_factors_ne_zero (v : BaileyStepUnits a q ρ₁ ρ₂) (n : ℕ) :
    qPochhammer (a * q * ↑(ρ₁⁻¹)) q n ≠ 0 ∧ qPochhammer (a * q * ↑(ρ₂⁻¹)) q n ≠ 0 := by
  have : Nontrivial R := NormOneClass.nontrivial
  simpa only [v.coe_denom, mul_ne_zero_iff] using (v.denom n).ne_zero

private theorem BaileyStepUnits.denom_ne_zero (v : BaileyStepUnits a q ρ₁ ρ₂)
    (hq : ‖q‖ < 1) : D ≠ 0 := by
  have h := v.denom_factors_ne_zero
  exact mul_ne_zero ((tprod_one_sub_mul_pow_ne_zero_iff hq _).2 fun n ↦ (h n).1)
    ((tprod_one_sub_mul_pow_ne_zero_iff hq _).2 fun n ↦ (h n).2)

private theorem summable_norm_bailey_weight (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖α n * W n‖ := by
  have hp := (tendsto_norm_qPochhammer_atTop hq (ρ₁ : R)).mul
    (tendsto_norm_qPochhammer_atTop hq (ρ₂ : R))
  rw [← Nat.cofinite_eq_atTop] at hp
  simpa only [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_assoc, mul_comm, mul_left_comm]
    using (Summable.mul_tendsto_const (f := fun n ↦ ‖α n * T ^ n‖)
      (by simpa using hα) hp)

/-- For `‖q‖ < 1`, absolute summability of `α n * T ^ n` with step ratio `T` implies
absolute summability of the transformed alpha sequence. -/
theorem summable_norm_baileyStepAlpha (v : BaileyStepUnits a q ρ₁ ρ₂) (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖baileyStepAlpha v α n‖ := by
  have h := v.denom_factors_ne_zero
  have hd := ((tendsto_norm_qPochhammer_atTop hq (a * q * ↑(ρ₁⁻¹))).mul
    (tendsto_norm_qPochhammer_atTop hq (a * q * ↑(ρ₂⁻¹)))).inv₀
      (mul_ne_zero (tprod_norm_one_sub_mul_pow_ne_zero hq fun n ↦ (h n).1)
        (tprod_norm_one_sub_mul_pow_ne_zero hq fun n ↦ (h n).2))
  rw [← Nat.cofinite_eq_atTop] at hd
  have hinv (n : ℕ) : ‖(↑((v.denom n)⁻¹) : R)‖ = ‖(v.denom n : R)‖⁻¹ :=
    map_units_inv normHom (v.denom n)
  simp only [baileyStepAlpha_apply, norm_mul, hinv, v.coe_denom]
  simpa only [norm_mul] using (Summable.mul_tendsto_const (f := fun n ↦ ‖α n * W n‖)
    (by simpa using summable_norm_bailey_weight hq hα) hd)

/-- For `‖q‖ < 1` and step ratio `‖T‖ < 1`, absolute summability of `α n * T ^ n` implies
absolute convergence of the weighted beta series. Only the original pair needs unit
denominators for this bound. -/
theorem summable_norm_baileyPair_mul_baileyStepWeight (u : BaileyUnits a q)
    (h : (α, β) ∈ baileyPair u) (hq : ‖q‖ < 1) (ht : ‖T‖ < 1)
    (hα : Summable fun n ↦ ‖α n * T ^ n‖) :
    Summable fun n ↦ ‖β n * W n‖ :=
  summable_norm_bailey_weight hq (summable_norm_baileyPair_mul_pow u h hq ht hα)

end NormedCommRing

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a q : 𝕜}
  {α β : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜ˣ}

local notation "P" z:max => (∏' k : ℕ, (1 - (z) * q ^ k))

private theorem tendsto_inv_qPochhammer_units {q z : 𝕜} (hq : ‖q‖ < 1) {u : ℕ → 𝕜ˣ}
    (hu : ∀ n, (u n : 𝕜) = qPochhammer z q n) :
    Tendsto (fun n ↦ ↑((u n)⁻¹) : ℕ → 𝕜) atTop (𝓝 (∏' n : ℕ, (1 - z * q ^ n))⁻¹) := by
  simp only [Units.val_inv_eq_inv_val, hu]
  exact tendsto_inv_qPochhammer_atTop hq z

-- Both finite formulas have the same reciprocal base factor. The remaining factor
-- is evaluated at n + j in the Bailey relation and at n - j in the transformed sum.
private theorem tendsto_bailey_sum (u : BaileyUnits a q) (hq : ‖q‖ < 1)
    (hα : Summable fun n ↦ ‖α n‖) {y : ℕ → 𝕜} {c : 𝕜} (hy : Tendsto y atTop (𝓝 c))
    {i : ℕ → ℕ → ℕ} (hi : ∀ j, Tendsto (fun n ↦ i n j) atTop atTop) :
    Tendsto (fun n ↦ ∑ j ∈ range (n + 1), α j * ↑((u.base (n - j))⁻¹) * y (i n j))
      atTop (𝓝 ((∑' j, α j) * (P q)⁻¹ * c)) := by
  simp_rw [sum_eq_tsum_indicator (L := SummationFilter.unconditional ℕ), ← tsum_mul_right]
  obtain ⟨B, hB⟩ := (tendsto_inv_qPochhammer_units hq u.coe_base).norm.bddAbove_range
  obtain ⟨C, hC⟩ := hy.norm.bddAbove_range
  refine tendsto_tsum_of_dominated_convergence ((hα.mul_right B).mul_right C) ?_ ?_
  · intro j
    have hb := (tendsto_inv_qPochhammer_units hq u.coe_base).comp (tendsto_sub_atTop_nat j)
    refine ((tendsto_const_nhds.mul hb).mul (hy.comp (hi j))).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [Set.indicator_of_mem (show j ∈ (↑(range (n + 1)) : Set ℕ) from
      mem_range_succ_iff.mpr hn)]
    rfl
  · have hb : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, rfl⟩)
    refine Eventually.of_forall fun n j ↦ (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    · exact hB ⟨_, rfl⟩
    · exact hC ⟨_, rfl⟩

/-- For a Bailey pair with `‖q‖ < 1` and absolutely summable first sequence, the second
sequence tends to the sum of the first divided by the two infinite denominator products. -/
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

private theorem BaileyStepUnits.tendsto_denom_inv (v : BaileyStepUnits a q ρ₁ ρ₂)
    (hq : ‖q‖ < 1) :
    Tendsto (fun n ↦ ↑((v.denom n)⁻¹) : ℕ → 𝕜) atTop (𝓝 D⁻¹) := by
  simp only [Units.val_inv_eq_inv_val (v.denom _), v.coe_denom, mul_inv]
  exact (tendsto_inv_qPochhammer_atTop hq _).mul (tendsto_inv_qPochhammer_atTop hq _)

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

/-- **Infinite Bailey transformation.** For a Bailey pair and two unit parameters
with unit denominator products, suppose `‖q‖ < 1`, the step ratio satisfies `‖T‖ < 1`,
and `α n * T ^ n` is absolutely summable. The weighted beta series then sums to the
product quotient times the transformed alpha series. For absolute convergence see
`summable_norm_baileyPair_mul_baileyStepWeight` and `summable_norm_baileyStepAlpha`. -/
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
