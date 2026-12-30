/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cesàro means

For a convergent sequence `a : ℕ → E` in a real normed space, the discrete Cesàro theorem
(`Filter.Tendsto.cesaro_smul`) extends immediately to the real-cutoff average
`x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n` (`TauCeti.tendsto_inv_smul_sum_Icc_floor`) by asymptotic
equivalence `⌊x⌋₊ ~ x`. For a sequence with convergent Cesàro means, the partial sums up to `⌊n t⌋`
normalized by `n` converge to `t` times the limit
(`Filter.Tendsto.inv_smul_sum_range_floor_mul`).

Conversely, if the Cesàro means `n⁻¹ • ∑_{i < n} u i` of a sequence converge, the terms grow
sublinearly: `n⁻¹ • u n → 0` (`TauCeti.tendsto_inv_smul_of_cesaro`), since `u n` is the difference
of consecutive partial sums. With `Filter.Tendsto.partialSups_div` this shows that the largest of
the first `n` terms is `o(n)`, which is how the maxima of a stationary sequence are controlled by
the ergodic theorem.

More generally, averages weighted by the increments of a monotone scale `b` tending to infinity,
`(b n)⁻¹ • ∑_{i < n} (b (i + 1) - b i) • u i`, converge to the limit of `u`
(`TauCeti.tendsto_inv_smul_sum_range_sub_smul`); for `b n = n` these are the Cesàro means. This is
the averaging step in the proof of Kronecker's lemma.

For real sequences, the last section collects facts about Cesàro means tending to `0`: a bounded
sequence tends to `0` in Cesàro mean in absolute value exactly when its square does, the Cesàro
limit of a product with a sequence that is Cesàro close to a constant, and the passage to the
subsequence along the multiples of `k ≥ 1`.

## Main results

* `TauCeti.tendsto_inv_smul_sum_Icc_floor`: real-cutoff Cesàro mean for convergent sequences.
* `Filter.Tendsto.inv_smul_sum_range_floor_mul`: partial sums up to `⌊n t⌋`, normalized by `n`;
  `Filter.Tendsto.sum_range_floor_mul_inv_sqrt_mul_sq` is the case of the squares of `x j / √n`.
* `TauCeti.tendsto_inv_smul_of_cesaro`: the terms of a Cesàro convergent sequence are `o(n)`.
* `TauCeti.tendsto_inv_smul_sum_range_sub_smul`: averages weighted by the increments of a monotone
  scale tending to infinity converge to the limit.
* `TauCeti.tendsto_cesaro_abs_iff_tendsto_cesaro_sq`: a bounded sequence tends to `0` in Cesàro
  mean in absolute value exactly when its square does; the forward direction holds for bounded
  triangular arrays (`TauCeti.tendsto_cesaro_sq_of_tendsto_cesaro_abs`).
* `TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub`: the Cesàro limit of a product `a b` when
  `a` is Cesàro close to a constant and `b` is bounded.
* `TauCeti.tendsto_cesaro_comp_mul`: if a nonnegative sequence tends to `0` in Cesàro mean, so does
  its subsequence along the multiples of `k ≥ 1`.
-/

public section

open Asymptotics Filter Finset Topology
open scoped NNReal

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

/-- If the Cesàro means `n⁻¹ • ∑_{i < n} u i` converge to `l`, then for every `t ≥ 0` the partial
sums up to `⌊n t⌋`, normalized by `n`, converge to `t • l`. -/
theorem _root_.Filter.Tendsto.inv_smul_sum_range_floor_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {l : E}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, u i) atTop (𝓝 l))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range ⌊n * t⌋₊, u i) atTop (𝓝 (t • l)) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  simp only [mul_comm _ t]
  have hdiv : Tendsto (fun n : ℕ ↦ (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
  refine (hdiv.smul (hc.comp (tendsto_nat_floor_mul_atTop t ht'))).congr fun n ↦ ?_
  rcases eq_or_ne ⌊t * n⌋₊ 0 with h | h
  · simp [h]
  · rw [Function.comp_apply, smul_smul]
    congr 1
    field_simp

/-- If the averages `n⁻¹ * ∑_{j < n} (x j) ^ 2` of the squares of a real sequence converge to `v`,
then for every `t ≥ 0` the sums of the squares of `x j / √n` over `j < ⌊n t⌋` converge to `v t`. -/
theorem _root_.Filter.Tendsto.sum_range_floor_mul_inv_sqrt_mul_sq {x : ℕ → ℝ} {v : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, x j ^ 2) atTop (𝓝 v)) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ range ⌊(n : ℝ≥0) * t⌋₊, ((√n)⁻¹ * x j) ^ 2) atTop
      (𝓝 (v * t)) := by
  rw [mul_comm]
  refine (hx.inv_smul_sum_range_floor_mul t.coe_nonneg).congr fun n ↦ ?_
  have hfloor : ⌊(n : ℝ) * t⌋₊ = ⌊(n : ℝ≥0) * t⌋₊ := by
    exact_mod_cast Nonneg.nat_floor_coe ((n : ℝ≥0) * t)
  simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_sum, hfloor, smul_eq_mul]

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

/-- **Sublinearity survives a shift by one.** If `n⁻¹ • u n → 0`, then `n⁻¹ • u (n - 1) → 0`. -/
theorem tendsto_inv_smul_sub_one {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {u : ℕ → E} (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u (n - 1)) atTop (𝓝 0) := by
  -- `(n + 1)⁻¹ • u n = (n / (n + 1)) • n⁻¹ • u n` for `n ≠ 0`, and `n / (n + 1) → 1`.
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).smul hu
  rw [smul_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hinv : (n : ℝ) / (n + 1) * (n : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp
  simp only [smul_smul, hinv, Nat.add_sub_cancel]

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

/-! ### Squares, products and multiples -/

/-- If the squares of a sequence tend to `0` in Cesàro mean, so do the absolute values. -/
theorem tendsto_cesaro_abs_of_tendsto_cesaro_sq {a : ℕ → ℝ}
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, |a n|) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ Real.le_sqrt_of_sq_le ?_) hsqrt
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hCS := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n ↦ |a n|)
  simp only [card_range, sq_abs] at hCS
  calc ((N : ℝ)⁻¹ * ∑ n ∈ range N, |a n|) ^ 2
      = (N : ℝ)⁻¹ ^ 2 * (∑ n ∈ range N, |a n|) ^ 2 := mul_pow _ _ _
    _ ≤ (N : ℝ)⁻¹ ^ 2 * (N * ∑ n ∈ range N, a n ^ 2) := by gcongr
    _ = (N : ℝ)⁻¹ * ∑ n ∈ range N, a n ^ 2 := by field_simp

/-- If a triangular array `a N n`, bounded in absolute value by `C` for `n < N`, tends to `0` in
Cesàro mean in absolute value, `N⁻¹ ∑_{n < N} |a N n| → 0`, then so do its squares. -/
theorem tendsto_cesaro_sq_of_tendsto_cesaro_abs {a : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : ∀ N, ∀ n < N, |a N n| ≤ C)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, |a N n|) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a N n ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) (by simpa using h.const_mul C)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hC N n (mem_range.1 hn)) (abs_nonneg _)

/-- **Cesàro means of absolute values and of squares.** A bounded sequence tends to `0` in Cesàro
mean in absolute value exactly when its square does. -/
theorem tendsto_cesaro_abs_iff_tendsto_cesaro_sq {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, |a n|) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n ^ 2) atTop (𝓝 0) :=
  ⟨tendsto_cesaro_sq_of_tendsto_cesaro_abs (a := fun _ ↦ a) fun _ n _ ↦ hC n,
    tendsto_cesaro_abs_of_tendsto_cesaro_sq⟩

/-- If `a` is Cesàro close to `α`, that is `N⁻¹ ∑_{n < N} |a n - α| → 0`, and `b` is bounded with
Cesàro limit `β`, then `a b` has Cesàro limit `α β`. -/
theorem tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub {a b : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |b n| ≤ C)
    {α β : ℝ} (hα : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, |a n - α|) atTop (𝓝 0))
    (hβ : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, b n) atTop (𝓝 β)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n * b n) atTop (𝓝 (α * β)) := by
  have hsplit (N : ℕ) : (N : ℝ)⁻¹ * ∑ n ∈ range N, a n * b n =
      (N : ℝ)⁻¹ * (∑ n ∈ range N, (a n - α) * b n) + α * ((N : ℝ)⁻¹ * ∑ n ∈ range N, b n) := by
    rw [mul_left_comm α, ← mul_add]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  simp_rw [hsplit]
  rw [← zero_add (α * β)]
  refine Tendsto.add (squeeze_zero_norm (fun N ↦ ?_) (by simpa using hα.const_mul C))
    (hβ.const_mul α)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹),
    mul_left_comm, mul_sum]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)

/-- If a nonnegative sequence tends to `0` in Cesàro mean, so does its subsequence along the
multiples of `k ≥ 1`. -/
theorem tendsto_cesaro_comp_mul {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) {k : ℕ} (hk : k ≠ 0)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, a (k * n)) atTop (𝓝 0) := by
  have hlim := (h.comp (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hk))).const_mul (k : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun N ↦ mul_nonneg (by positivity) (sum_nonneg fun n _ ↦ h0 _))
    (fun N ↦ ?_) hlim
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  -- The multiples of `k` with cofactor below `N` are among the numbers below `k N`.
  have hsum : ∑ n ∈ range N, a (k * n) ≤ ∑ n ∈ range (k * N), a n := by
    rw [← sum_image (f := a) (g := (k * ·)) fun _ _ _ _ hab ↦ Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero hk) hab]
    refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ h0 _
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
    exact mem_range.2 (Nat.mul_lt_mul_of_pos_left (mem_range.1 hn) (Nat.pos_of_ne_zero hk))
  simp only [Function.comp_apply, id_eq, Nat.cast_mul, mul_inv]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  gcongr

end TauCeti
