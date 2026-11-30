/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Sqrt

/-!
# Cesàro means

For a convergent sequence `a : ℕ → E` in a real normed space, the discrete Cesàro theorem
(`Filter.Tendsto.cesaro_smul`) extends immediately to the real-cutoff average
`x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n` (`TauCeti.tendsto_inv_smul_sum_Icc_floor`) by asymptotic
equivalence `⌊x⌋₊ ~ x`.

This file also provides discrete Cesàro arithmetic and comparison lemmas: constant averages
(`TauCeti.cesaro_const`, `TauCeti.tendsto_cesaro_const`), Cesàro limits of products
(`TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub`), equivalence between `a` and `a²` Cesàro
decay for bounded nonnegative sequences (`TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`), and
stability under passing to multiples `n ↦ a (k * n)` (`TauCeti.tendsto_cesaro_mul_nat_of_nonneg`).

## Main results

* `TauCeti.tendsto_inv_smul_sum_Icc_floor`: real-cutoff Cesàro mean for convergent sequences.
* `TauCeti.cesaro_const`, `TauCeti.tendsto_cesaro_const`: Cesàro means of constant sequences.
* `TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub`: Cesàro limit of a product when one factor
  converges to a constant in Cesàro mean of absolute differences and the other is bounded with a
  Cesàro limit.
* `TauCeti.tendsto_cesaro_iff_tendsto_cesaro_sq`: equivalence between `N⁻¹ ∑_{n < N} a n → 0` and
  `N⁻¹ ∑_{n < N} (a n)² → 0` for bounded nonnegative sequences.
* `TauCeti.tendsto_cesaro_mul_nat_of_nonneg`: Cesàro convergence to `0` of a nonnegative sequence
  passes to `n ↦ a (k * n)` for `0 < k`.
-/

public section

open Filter Finset Topology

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

/-- For `N ≥ 1`, the Cesàro mean of a constant `c` is `c`. -/
theorem cesaro_const {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜] (c : 𝕜) {N : ℕ} (hN : 0 < N) :
    (N : 𝕜)⁻¹ * ∑ _n ∈ Finset.range N, c = c := by
  have hN0 : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- The Cesàro means of a constant sequence converge to that constant. -/
theorem tendsto_cesaro_const {𝕜 : Type*} [TopologicalSpace 𝕜] [DivisionRing 𝕜] [CharZero 𝕜]
    (c : 𝕜) :
    Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ * ∑ _n ∈ Finset.range N, c) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ hN ↦ (cesaro_const c hN).symm⟩)

/-- If `c₁` is Cesàro close to `α` in absolute value, `N⁻¹ ∑_{n < N} |c₁ n - α| → 0`, and
`c₂` is bounded with Cesàro limit `β`, then `c₁ * c₂` has Cesàro limit `α * β`. -/
theorem tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub {c₁ c₂ : ℕ → ℝ} {C α β : ℝ}
    (hc₂ : ∀ n, |c₂ n| ≤ C)
    (hα : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |c₁ n - α|) atTop (𝓝 0))
    (hβ : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₂ n) atTop (𝓝 β)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₁ n * c₂ n) atTop (𝓝 (α * β)) := by
  have hsplit : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₁ n * c₂ n =
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n) +
        α * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c₂ n) := fun N ↦ by
    have : ∑ n ∈ Finset.range N, c₁ n * c₂ n =
        (∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n) + α * ∑ n ∈ Finset.range N, c₂ n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [this, mul_add]
    ring
  simp_rw [hsplit]
  rw [← zero_add (α * β)]
  refine Tendsto.add ((tendsto_zero_iff_abs_tendsto_zero _).mpr ?_) (hβ.const_mul α)
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
    (by simpa only [mul_zero] using hα.const_mul C)
  dsimp only [Function.comp_def]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    |∑ n ∈ Finset.range N, (c₁ n - α) * c₂ n|
        ≤ ∑ n ∈ Finset.range N, |(c₁ n - α) * c₂ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, C * |c₁ n - α| := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hc₂ n) (abs_nonneg _)
    _ = C * ∑ n ∈ Finset.range N, |c₁ n - α| := (Finset.mul_sum _ _ _).symm

/-- For a bounded nonnegative sequence `a`, `N⁻¹ ∑_{n < N} a n → 0` implies
`N⁻¹ ∑_{n < N} (a n)² → 0`. -/
theorem tendsto_cesaro_sq_of_tendsto_cesaro {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun N ↦ ?_)
    (by simpa only [mul_zero] using h.const_mul C)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (haC n) (ha0 n)

/-- If the Cesàro means of `(a n)²` tend to `0`, then the Cesàro means of `a n` (for `a n ≥ 0`)
tend to `0`. -/
theorem tendsto_cesaro_of_tendsto_cesaro_sq {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  -- By Cauchy–Schwarz, the squared Cesàro means tend to `0`.
  have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_) h
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := a)
      rw [Finset.card_range] at hcs
      rw [mul_pow, pow_two ((N : ℝ)⁻¹)]
      calc
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, a n) ^ 2
            ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.range N, a n ^ 2) := by
              gcongr
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2 := by field_simp [hN0.ne']
  have hnonneg : ∀ N : ℕ, 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n := fun N ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ ha0 n)
  simpa only [Function.comp_def, Real.sqrt_sq (hnonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- For a bounded nonnegative sequence `a`, Cesàro convergence of `a` to `0` is equivalent to
Cesàro convergence of `a²` to `0`. -/
theorem tendsto_cesaro_iff_tendsto_cesaro_sq {a : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haC : ∀ n, a n ≤ C) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0) :=
  ⟨tendsto_cesaro_sq_of_tendsto_cesaro ha0 haC, tendsto_cesaro_of_tendsto_cesaro_sq ha0⟩

/-- If `a : ℕ → ℝ` is nonnegative and `k ≥ 1`, then Cesàro convergence of `a` to `0` passes to
`n ↦ a (k * n)`. -/
theorem tendsto_cesaro_mul_nat_of_nonneg {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (k * n)) atTop (𝓝 0) := by
  have hk_mul : Tendsto (fun N : ℕ ↦ (k : ℝ) * (((k * N : ℕ) : ℝ)⁻¹ *
      ∑ m ∈ Finset.range (k * N), a m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (h.comp (tendsto_id.const_mul_atTop' hk)).const_mul (k : ℝ)
  refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ ha0 _)) (fun N ↦ ?_) hk_mul
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsum : ∑ n ∈ Finset.range N, a (k * n) ≤ ∑ m ∈ Finset.range (k * N), a m := by
      rw [← Finset.sum_image (f := a) (g := (k * ·))
        (fun x _ y _ hxy ↦ Nat.mul_left_cancel hk hxy)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ ha0 m)
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      rw [Finset.mem_range] at hn ⊢
      exact Nat.mul_lt_mul_of_pos_left hn hk
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (k * n)
          ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range (k * N), a m :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0.le)
      _ = (k : ℝ) * (((k * N : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (k * N), a m) := by
            push_cast
            field_simp [hN0.ne', hk0.ne']

end TauCeti
