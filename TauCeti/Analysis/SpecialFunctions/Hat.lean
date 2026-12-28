/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The hat function

The hat (tent) function `φ t = max 0 (1 − |t|)` is the continuous piecewise linear function that
is `1` at the origin, vanishes outside `(-1, 1)` and is linear on `[-1, 0]` and on `[0, 1]`. Its
integer translates `t ↦ φ (t − k)` are the nodal basis of piecewise linear interpolation on the
integers.

## Main results

* `continuous_hatFunction`: the hat function is continuous.
* `hatFunction_eq_zero_iff`: it vanishes exactly when `1 ≤ |t|`.
* `hatFunction_div`: the hat function rescaled to `[-L, L]` is the clipped triangle
  `max 0 (1 - |y| / L)`.
* `max_zero_one_sub_abs_div_eq_zero_of_le`: the hat function rescaled to `[-L, L]` vanishes on
  `L ≤ |y|`.
* `hatFunction_of_mem_Icc`, `hatFunction_sub_one`: on `[0, 1]`, `φ t = 1 − t` and `φ (t − 1) = t`.
* `hatFunction_intCast_eq_zero`, `hatFunction_sub_intCast_eq_zero`: the hat function vanishes at
  nonzero integers, and on a cell `[m, m + 1]` every integer translate other than those centred
  at `m` and `m + 1` vanishes.
* `hatFunction_add_sub_intCast`: every integer translate of the hat function is affine on each
  cell `[m, m + 1]`.
* `hatFunction_sub_eq_min`: a translate of the hat function is a second difference of
  `k ↦ min k u`.
* `sum_range_hatFunction_sub_natCast`: the translates centred at `0, …, n` sum to one on `[0, n]`.
-/

public section

namespace TauCeti

/-- The hat function `φ t = max 0 (1 − |t|)`, supported in `[-1, 1]`. -/
noncomputable def hatFunction (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The defining formula of the hat function. -/
theorem hatFunction_def (t : ℝ) : hatFunction t = max 0 (1 - |t|) := by
  rw [hatFunction]

/-- The hat function is continuous. -/
@[fun_prop] theorem continuous_hatFunction : Continuous hatFunction := by
  unfold hatFunction
  fun_prop

/-- The hat function is nonnegative. -/
theorem hatFunction_nonneg (t : ℝ) : 0 ≤ hatFunction t :=
  le_max_left _ _

/-- The hat function is at most one. -/
theorem hatFunction_le_one (t : ℝ) : hatFunction t ≤ 1 := by
  rw [hatFunction]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg t))

/-- The hat function is even. -/
@[simp] theorem hatFunction_neg (t : ℝ) : hatFunction (-t) = hatFunction t := by
  rw [hatFunction, hatFunction, abs_neg]

/-- The hat function takes the value one at the origin. -/
@[simp] theorem hatFunction_zero : hatFunction 0 = 1 := by
  rw [hatFunction, abs_zero, sub_zero, max_eq_right zero_le_one]

/-- The hat function vanishes exactly outside `(-1, 1)`. -/
theorem hatFunction_eq_zero_iff {t : ℝ} : hatFunction t = 0 ↔ 1 ≤ |t| := by
  rw [hatFunction, max_eq_left_iff, sub_nonpos]

/-- The hat function rescaled to `[-L, L]` is the clipped triangle `max 0 (1 - |y| / L)`. -/
theorem hatFunction_div {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    hatFunction (y / L) = max 0 (1 - |y| / L) := by
  rw [hatFunction_def, abs_div, abs_of_nonneg hL]

/-- The clipped triangle `max 0 (1 - |y| / L)` of a positive width `L`, the hat function rescaled
to `[-L, L]`, vanishes on `L ≤ |y|`. -/
theorem max_zero_one_sub_abs_div_eq_zero_of_le {L y : ℝ} (hL : 0 < L) (hy : L ≤ |y|) :
    max 0 (1 - |y| / L) = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div hL).2 hy))

/-- On `[0, 1]`, the hat function is `1 − t`. -/
theorem hatFunction_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hatFunction t = 1 - t := by
  rw [hatFunction, abs_of_nonneg h0, max_eq_right (by linarith)]

/-- On `[0, 1]`, the hat function at `t − 1` is `t`. -/
theorem hatFunction_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hatFunction (t - 1) = t := by
  rw [hatFunction, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

/-- The hat function vanishes at every nonzero integer. -/
theorem hatFunction_intCast_eq_zero {z : ℤ} (hz : z ≠ 0) : hatFunction z = 0 :=
  hatFunction_eq_zero_iff.2 (by exact_mod_cast Int.one_le_abs hz)

/-- On the cell `[m, m + 1]` the integer translate `u ↦ φ(u − k)` vanishes unless `k` is one of
the cell's endpoints `m`, `m + 1`. -/
theorem hatFunction_sub_intCast_eq_zero {m k : ℤ} {u : ℝ} (hm : m ≤ u) (hu : u ≤ m + 1)
    (hk : k ≠ m) (hk' : k ≠ m + 1) : hatFunction (u - k) = 0 := by
  refine hatFunction_eq_zero_iff.2 ?_
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (m : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : m + 2 ≤ k)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- On the cell `[m, m + 1]` every integer translate of the hat function is affine:
`φ(m + θ − k) = (1 − θ) φ(m − k) + θ φ(m + 1 − k)` for `θ ∈ [0, 1]`. -/
theorem hatFunction_add_sub_intCast (m k : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    hatFunction (m + θ - k) =
      (1 - θ) * hatFunction (m - k) + θ * hatFunction (m + 1 - k) := by
  have hone : hatFunction 1 = 0 := by simpa using hatFunction_intCast_eq_zero one_ne_zero
  rcases eq_or_ne k m with rfl | hkm
  · simp [hatFunction_of_mem_Icc h0 h1, hone]
  rcases eq_or_ne k (m + 1) with rfl | hkm'
  · simp [hatFunction_sub_one h0 h1, sub_add_cancel_left, hone]
  rw [hatFunction_sub_intCast_eq_zero (u := m + θ) (by linarith) (by linarith) hkm hkm',
    hatFunction_sub_intCast_eq_zero (u := m) le_rfl (by linarith) hkm hkm',
    hatFunction_sub_intCast_eq_zero (u := m + 1) (by linarith) le_rfl hkm hkm']
  ring

/-- A translate of the hat function is a second difference of the function `k ↦ min k u`. -/
theorem hatFunction_sub_eq_min (u k : ℝ) :
    hatFunction (u - k) = 2 * min k u - min (k - 1) u - min (k + 1) u := by
  rw [hatFunction]
  grind

/-- The translates of the hat function centred at `0, …, n` form a partition of unity on
`[0, n]`. -/
theorem sum_range_hatFunction_sub_natCast {n : ℕ} {u : ℝ} (h0 : 0 ≤ u) (hn : u ≤ n) :
    ∑ k ∈ Finset.range (n + 1), hatFunction (u - k) = 1 := by
  have h (m : ℕ) : ∑ k ∈ Finset.range m, hatFunction (u - k) =
      min ((m : ℝ) - 1) u - min (m : ℝ) u + 1 := by
    induction m with
    | zero => simp [h0]; grind
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hatFunction_sub_eq_min]
      push_cast
      grind
  rw [h]
  push_cast
  grind

end TauCeti
