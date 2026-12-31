/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Floor.Semifield

/-!
# Comparing two sequences on a sparse grid

Two sequences `f` and `g` in a linearly ordered group that are close at the times `⌊j y⌋₊`,
`j = 0, 1, …`, are close at all times, if `g` moves little and `f` rises little over times of length
`2 y`. No bound on the descents of `f` is needed: a descent of `f` below `g` would have to be
followed by a rise before the next time of the grid. This is
`TauCeti.abs_sub_le_of_abs_floor_sub_le`. In the same way, a sequence that rises little over times
of length `3 y`, and moves little between successive times of the grid, moves little over all times
of length `y` (`TauCeti.abs_sub_le_of_abs_floor_succ_sub_le`).

The bound passes from convergence at fixed times to uniform convergence for processes whose rises
are easier to control than their descents, such as the height process of a random forest.
-/

public section

namespace TauCeti

/-- Let `y ≥ 1`. Every time `k` lies in a cell `j y ≤ k < (j + 1) y` of the grid, at most `2 y`
after the time `⌊j y⌋₊` of the grid. -/
private theorem exists_mul_le_lt_succ_mul_le_floor_add {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {y : R} (hy1 : 1 ≤ y) (k : ℕ) :
    ∃ j : ℕ, j * y ≤ k ∧ k < (j + 1 : ℕ) * y ∧ (k : R) ≤ ⌊j * y⌋₊ + 2 * y := by
  have hy : 0 < y := zero_lt_one.trans_le hy1
  set j := ⌊k / y⌋₊
  have hj' : k < (j + 1 : ℕ) * y :=
    (div_lt_iff₀ hy).1 (by simpa using Nat.lt_floor_add_one (k / y))
  refine ⟨j, (le_div_iff₀ hy).1 (Nat.floor_le (by positivity)), hj', ?_⟩
  calc (k : R) ≤ j * y + y := hj'.le.trans_eq (by push_cast; ring)
    _ ≤ (⌊j * y⌋₊ + 1) + y := by gcongr; exact (Nat.lt_floor_add_one _).le
    _ ≤ ⌊j * y⌋₊ + 2 * y := by rw [two_mul, ← add_assoc]; gcongr

/-- Let `y > 0`. If two sequences `f` and `g` are within `u` of each other at the times `⌊j y⌋₊`
with `j y ≤ K + y`, and if from any time `i ≤ K` to any later time `l ≤ i + 2 y` the sequence `f`
rises by at most `r` and the sequence `g` moves by at most `w`, then `f` and `g` are within
`u + r + w` of each other at all times `k ≤ K`. -/
theorem abs_sub_le_of_abs_floor_sub_le {R α : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f g : ℕ → α} {y : R} (hy : 0 < y) {K : ℕ} {r w u : α}
    (hf : ∀ i l : ℕ, i ≤ l → i ≤ K → l ≤ i + 2 * y → f l ≤ f i + r)
    (hg : ∀ i l : ℕ, i ≤ l → i ≤ K → l ≤ i + 2 * y → |g l - g i| ≤ w)
    (hu : ∀ j : ℕ, j * y ≤ K + y → |f ⌊j * y⌋₊ - g ⌊j * y⌋₊| ≤ u) {k : ℕ} (hk : k ≤ K) :
    |f k - g k| ≤ u + r + w := by
  have hkK : (k : R) ≤ K := Nat.cast_le.2 hk
  rcases lt_or_ge y 1 with hy1 | hy1
  · -- If `y < 1`, then `k` is a time of the grid.
    have hle : (k : R) ≤ ⌈k / y⌉₊ * y := le_ceil_div_mul hy
    have hlt : ⌈k / y⌉₊ * y < k + y := ceil_div_mul_lt_add k.cast_nonneg hy
    have hfloor : ⌊⌈k / y⌉₊ * y⌋₊ = k :=
      (Nat.floor_eq_iff (k.cast_nonneg.trans hle)).2 ⟨hle, hlt.trans (by gcongr)⟩
    have hk2 : (k : R) ≤ k + 2 * y := le_add_of_nonneg_right (by positivity)
    have h1 := hf k k le_rfl hk hk2
    have h2 := (abs_nonneg _).trans (hg k k le_rfl hk hk2)
    have h3 := hu ⌈k / y⌉₊ (hlt.le.trans (by gcongr))
    rw [hfloor] at h3
    grind
  -- Let `j y ≤ k < (j + 1) y`.
  obtain ⟨j, hj, hj', hki⟩ := exists_mul_le_lt_succ_mul_le_floor_add hy1 k
  have hsucc : (j + 1 : ℕ) * y = j * y + y := by push_cast; ring
  have hik : ⌊j * y⌋₊ ≤ k := Nat.floor_le_of_le hj
  have hkl : k ≤ ⌊(j + 1 : ℕ) * y⌋₊ := Nat.le_floor hj'.le
  have hlk : (⌊(j + 1 : ℕ) * y⌋₊ : R) ≤ k + 2 * y := calc
    (⌊(j + 1 : ℕ) * y⌋₊ : R) ≤ j * y + y := (Nat.floor_le (by positivity)).trans_eq hsucc
    _ ≤ k + 2 * y := by gcongr; exact le_mul_of_one_le_left hy.le one_le_two
  have h1 := hf _ _ hik (hik.trans hk) hki
  have h2 := hf _ _ hkl hk hlk
  have h3 := abs_le.1 (hg _ _ hik (hik.trans hk) hki)
  have h4 := abs_le.1 (hg _ _ hkl hk hlk)
  have h5 := abs_le.1 (hu j (hj.trans (hkK.trans (le_add_of_nonneg_right hy.le))))
  have h6 := abs_le.1 (hu (j + 1) (by rw [hsucc]; gcongr; exact hj.trans hkK))
  exact abs_le.2 ⟨by grind, by grind⟩

/-- Let `y > 0`. If from any time `i ≤ K` to any later time `l ≤ i + 3 y` the sequence `f` rises by
at most `r`, and `f` moves by at most `u` between any two successive times `⌊j y⌋₊` and
`⌊(j + 1) y⌋₊` with `j y ≤ K + y`, then `f` moves by at most `2 (r + u)` between any two times
`i ≤ l ≤ K` with `l ≤ i + y`. -/
theorem abs_sub_le_of_abs_floor_succ_sub_le {R α : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : ℕ → α} {y : R} (hy : 0 < y) {K : ℕ} {r u : α}
    (hf : ∀ i l : ℕ, i ≤ l → i ≤ K → l ≤ i + 3 * y → f l ≤ f i + r)
    (hu : ∀ j : ℕ, j * y ≤ K + y → |f ⌊(j + 1 : ℕ) * y⌋₊ - f ⌊j * y⌋₊| ≤ u) {i l : ℕ}
    (hil : i ≤ l) (hl : l ≤ K) (hly : l ≤ i + y) : |f l - f i| ≤ 2 • (r + u) := by
  have hr : 0 ≤ r := by
    simpa using hf i i le_rfl (hil.trans hl) (le_add_of_nonneg_right (by positivity))
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 (by simpa using by positivity))
  have hiK : (i : R) ≤ K := Nat.cast_le.2 (hil.trans hl)
  rcases lt_or_ge y 1 with hy1 | hy1
  · -- If `y < 1`, then `i = l`.
    have h : (l : R) < (i + 1 : ℕ) := hly.trans_lt (by push_cast; gcongr)
    obtain rfl : i = l := hil.antisymm (Nat.lt_succ_iff.1 (Nat.cast_lt.1 h))
    simpa using nsmul_nonneg (add_nonneg hr hu0) 2
  -- Let `j y ≤ i < (j + 1) y`, so that `l ≤ (j + 2) y`.
  obtain ⟨j, hj, hj', hi2⟩ := exists_mul_le_lt_succ_mul_le_floor_add hy1 i
  have hsucc (j : ℕ) : (j + 1 : ℕ) * y = j * y + y := by push_cast; ring
  have hji : ⌊j * y⌋₊ ≤ i := Nat.floor_le_of_le hj
  have hlj : l ≤ ⌊(j + 1 + 1 : ℕ) * y⌋₊ :=
    Nat.le_floor (hly.trans (by rw [hsucc]; gcongr))
  have hi3 : (i : R) ≤ ⌊j * y⌋₊ + 3 * y := hi2.trans (by gcongr; norm_num)
  have hl3 : (⌊(j + 1 + 1 : ℕ) * y⌋₊ : R) ≤ l + 3 * y := calc
    (⌊(j + 1 + 1 : ℕ) * y⌋₊ : R) ≤ j * y + y + y :=
      (Nat.floor_le (by positivity)).trans_eq (by rw [hsucc, hsucc])
    _ ≤ l + y + y + y := by
      grw [hj, Nat.cast_le.2 hil]; exact le_add_of_nonneg_right hy.le
    _ = l + 3 * y := by ring
  have h1 := hf _ _ hil (hil.trans hl)
    (hly.trans (by gcongr; exact le_mul_of_one_le_left hy.le (by norm_num)))
  have h2 := hf _ _ hji (hji.trans (hil.trans hl)) hi3
  have h3 := hf _ _ hlj hl hl3
  have h4 := abs_le.1 (hu j (hj.trans (hiK.trans (le_add_of_nonneg_right hy.le))))
  have h5 := abs_le.1 (hu (j + 1) (by rw [hsucc]; gcongr; exact hj.trans hiK))
  rw [two_nsmul]
  exact abs_le.2 ⟨by grind, by grind⟩

end TauCeti
