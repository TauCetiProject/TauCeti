/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Monotone additive functions on `ℝ≥0` and `(0, ∞)`

A monotone function `f : ℝ≥0 → ℝ` with `f (s + t) = f s + f t` is linear, `f t = t * f 1`. This is
the monotone case of Cauchy's functional equation. It identifies a quantity of a process with
stationary independent increments that adds up along time and grows with time, such as the
variance of a Lévy process at time `t`, as `t` times its value at time `1`.

It follows from the version on `(0, ∞)`, which needs only multiples by natural numbers: a function
`H` that is monotone on `(0, ∞)`, with `H (n * y) = n * H y` for every natural `n ≥ 1`, satisfies
`H y = y * H 1`.

## Main results

* `MonotoneOn.apply_eq_mul_of_map_natCast_mul`: the version on `(0, ∞)`.
* `Monotone.apply_eq_mul_of_map_add`: the version for additive functions on `ℝ≥0`.
-/

public section

open Set
open scoped NNReal

/-- A monotone function on `(0, ∞)` with `H(n y) = n H(y)` for every natural `n ≥ 1` is linear. -/
theorem MonotoneOn.apply_eq_mul_of_map_natCast_mul {H : ℝ → ℝ} (hH : MonotoneOn H (Ioi 0))
    (h : ∀ n : ℕ, 0 < n → ∀ y, 0 < y → H (n * y) = n * H y) {y : ℝ} (hy : 0 < y) :
    H y = y * H 1 := by
  have h0 {z : ℝ} (hz : 0 < z) : 0 ≤ H z := by
    have h2 := h 2 two_pos z hz
    rw [Nat.cast_two] at h2
    linarith [hH hz (mem_Ioi.2 (by positivity : 0 < 2 * z)) (by linarith)]
  have hnat (n : ℕ) (hn : 0 < n) : H n = n * H 1 := by simpa using h n hn 1 one_pos
  -- `m ≤ n y < m + 1` gives `m H(1) ≤ n H(y) ≤ (m + 1) H(1)`.
  have key (n : ℕ) (hn : 0 < n) : |n * (H y - y * H 1)| ≤ H 1 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlow : (⌊n * y⌋₊ : ℝ) * H 1 ≤ n * H y := by
      rcases Nat.eq_zero_or_pos ⌊n * y⌋₊ with h' | h'
      · simpa [h'] using mul_nonneg hn'.le (h0 hy)
      · rw [← hnat _ h', ← h n hn y hy]
        exact hH (Nat.cast_pos.2 h' : (0 : ℝ) < _) (mul_pos hn' hy)
          (Nat.floor_le (by positivity))
    have hup : n * H y ≤ (⌊n * y⌋₊ + 1 : ℝ) * H 1 := by
      have := hnat (⌊n * y⌋₊ + 1) (Nat.succ_pos _)
      push_cast at this
      rw [← this, ← h n hn y hy]
      exact hH (mul_pos hn' hy) (mem_Ioi.2 (by positivity)) (Nat.lt_floor_add_one _).le
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hn' hy).le) (h0 one_pos)
    have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (n * y)).le (h0 one_pos)
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (H 1 / |H y - y * H 1|)
  have hpos : 0 < |H y - y * H 1| := abs_pos.2 (sub_ne_zero.2 hne)
  have hn0 : 0 < n := Nat.cast_pos.1 ((div_nonneg (h0 one_pos) hpos.le).trans_lt hn)
  have := key n hn0
  rw [abs_mul, Nat.abs_cast] at this
  exact (((div_lt_iff₀ hpos).1 hn).trans_le this).false

/-- A monotone additive function `f : ℝ≥0 → ℝ` is linear: `f t = t * f 1`. -/
theorem Monotone.apply_eq_mul_of_map_add {f : ℝ≥0 → ℝ} (hf : Monotone f)
    (hadd : ∀ s t, f (s + t) = f s + f t) (t : ℝ≥0) : f t = t * f 1 := by
  have hf0 : f 0 = 0 := by simpa using hadd 0 0
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hf0]
  -- As an additive map, `f` commutes with multiplication by natural numbers.
  let F : ℝ≥0 →+ ℝ := ⟨⟨f, hf0⟩, hadd⟩
  have hmul (n : ℕ) (s : ℝ≥0) : f (n * s) = n * f s := by
    simpa [F] using map_nsmul F n s
  have h := MonotoneOn.apply_eq_mul_of_map_natCast_mul (H := fun y ↦ f y.toNNReal)
    (fun x _ y _ hxy ↦ hf (Real.toNNReal_mono hxy))
    (fun n _ y _ ↦ by rw [Real.toNNReal_mul n.cast_nonneg, Real.toNNReal_natCast, hmul])
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
  simpa using h
