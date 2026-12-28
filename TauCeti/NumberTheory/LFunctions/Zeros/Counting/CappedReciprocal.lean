/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Capped reciprocal weights and height bands

Split each absolute-height band into positive and negative ordinates. An upper bound on the
mass in each band bounds the sum weighted by `min 1 ‖ρ‖⁻¹` in terms of a harmonic number.
Conversely, in a strip of bounded height the weighted sum controls the total mass.
-/

public section

open Complex
open scoped Nat

namespace TauCeti

private theorem min_one_inv_norm_le_two_div_floor_add_one (ρ : ℂ) :
    min 1 ‖ρ‖⁻¹ ≤ 2 / (⌊|ρ.im|⌋₊ + 1 : ℝ) := by
  let k := ⌊|ρ.im|⌋₊
  have hk : (k : ℝ) ≤ ‖ρ‖ := (Nat.floor_le (abs_nonneg _)).trans (abs_im_le_norm _)
  rcases Nat.eq_zero_or_pos k with hz | hp
  · have hf : ⌊|ρ.im|⌋₊ = 0 := hz
    exact (min_le_left _ _).trans (by norm_num [hf])
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hp
  calc
    min 1 ‖ρ‖⁻¹ ≤ (k : ℝ)⁻¹ := (min_le_right ..).trans (inv_anti₀ hk' hk)
    _ ≤ 2 / ((k : ℝ) + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hk' (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hp
      linarith

/-- For points of the open strip `0 < re ρ < 1` with `|im ρ| ≤ T`, the total mass is at most
`T + 1` times the mass weighted by `min 1 ‖ρ‖⁻¹`. -/
theorem sum_le_mul_of_sum_mul_min_inv_norm_le (m : ℂ → ℝ) {S : Finset ℂ} {T B : ℝ}
    (hT : 0 ≤ T) (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hS : ∀ ρ ∈ S, ρ.re ∈ Set.Ioo 0 1 ∧ |ρ.im| ≤ T)
    (hcount : ∑ ρ ∈ S, m ρ * min 1 ‖ρ‖⁻¹ ≤ B) :
    ∑ ρ ∈ S, m ρ ≤ (T + 1) * B := by
  rw [← div_le_iff₀' (by positivity : 0 < T + 1), Finset.sum_div]
  refine (Finset.sum_le_sum fun ρ hρ ↦ ?_).trans hcount
  rw [div_eq_mul_inv]
  have := hm ρ hρ
  gcongr
  obtain ⟨hr, hi⟩ := hS ρ hρ
  apply le_min (inv_le_one_of_one_le₀ (by linarith))
  rcases eq_or_ne ρ 0 with rfl | hn
  · simp at hr
  exact inv_anti₀ (norm_pos_iff.mpr hn) ((norm_le_abs_re_add_abs_im _).trans (by
    rw [abs_of_pos hr.1]
    linarith [hr.2]))

/-- Sum a nonnegative weight against the mass of the bands
`j ≤ |Im ρ| < j + 1`, allowing a different upper bound in each band. -/
theorem sum_mul_le_of_floor_abs_im_band_le (m : ℂ → ℝ) {S : Finset ℂ} {K : ℕ}
    (w B : ℕ → ℝ) (hS : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ < K)
    (hw : ∀ j < K, 0 ≤ w j) (hB : ∀ j < K, ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = j, m ρ ≤ B j) :
    ∑ ρ ∈ S, m ρ * w ⌊|ρ.im|⌋₊ ≤ ∑ j ∈ Finset.range K, B j * w j := by
  have hk : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ ∈ Finset.range K :=
    fun ρ hρ ↦ Finset.mem_range.mpr (hS ρ hρ)
  rw [← sum_sum_filter_mul_eq_sum_mul_comp hk m w]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
    (hB j (Finset.mem_range.mp hj)) (hw j (Finset.mem_range.mp hj))

/-- A uniform mass bound `B` on each of the first `K` absolute-height bands gives a
`2 * B * harmonic K` bound on the sum with capped reciprocal norm weights. -/
theorem sum_mul_min_inv_norm_le_harmonic (m : ℂ → ℝ) {S : Finset ℂ} {K : ℕ} {B : ℝ}
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ) (hS : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ < K)
    (hcount : ∀ k < K, ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = k, m ρ ≤ B) :
    ∑ ρ ∈ S, m ρ * min 1 ‖ρ‖⁻¹ ≤ 2 * B * (harmonic K : ℝ) := by
  calc
    _ ≤ ∑ ρ ∈ S, m ρ * (2 / (⌊|ρ.im|⌋₊ + 1 : ℝ)) :=
      Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left
        (min_one_inv_norm_le_two_div_floor_add_one ρ) (hm ρ hρ)
    _ ≤ ∑ j ∈ Finset.range K, B * (2 / (j + 1 : ℝ)) :=
      sum_mul_le_of_floor_abs_im_band_le m (fun j ↦ 2 / (j + 1 : ℝ)) (fun _ ↦ B)
        hS (fun _ _ ↦ by positivity) hcount
    _ = _ := by
      simp [harmonic, Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The mass in the absolute-height band `k ≤ |Im ρ| < k + 1` is bounded by the sum
of the budgets for the signed bands of radius one about `k` and `-k`. The two pieces
are disjoint even at `k = 0`. -/
theorem sum_filter_floor_abs_im_eq_le_of_band_le (m : ℂ → ℝ) {S : Finset ℂ} {k : ℕ} {B : ℝ → ℝ}
    (hband : ∀ t : ℝ, |t| = k → ∀ V ⊆ S,
      (∀ ρ ∈ V, |ρ.im - t| ≤ 1) → ∑ ρ ∈ V, m ρ ≤ B t) :
    ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = k, m ρ ≤ B k + B (-k : ℝ) := by
  let V := S.filter fun ρ ↦ ⌊|ρ.im|⌋₊ = k
  have hb (ρ : ℂ) (hρ : ρ ∈ V) : (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (k : ℝ) + 1 := by
    have he := (Finset.mem_filter.mp hρ).2
    exact ⟨he ▸ Nat.floor_le (abs_nonneg _), he ▸ Nat.lt_floor_add_one _⟩
  have hplus := hband k (Nat.abs_cast k) (V.filter fun ρ ↦ 0 ≤ ρ.im)
    (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by
      intro ρ hρ
      obtain ⟨hρ, hpos⟩ := Finset.mem_filter.mp hρ
      have h := hb ρ hρ
      rw [abs_of_nonneg hpos] at h
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hminus := hband (-(k : ℝ)) (by simp) (V.filter fun ρ ↦ ¬ 0 ≤ ρ.im)
    (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by
      intro ρ hρ
      obtain ⟨hρ, hneg⟩ := Finset.mem_filter.mp hρ
      have h := hb ρ hρ
      rw [abs_of_neg (lt_of_not_ge hneg)] at h
      exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)
  rw [← Finset.sum_filter_add_sum_filter_not V (fun ρ ↦ 0 ≤ ρ.im) m]
  exact add_le_add hplus hminus

end TauCeti
