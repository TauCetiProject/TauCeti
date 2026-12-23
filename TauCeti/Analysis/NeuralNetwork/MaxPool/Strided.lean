/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Analysis.NeuralNetwork.MaxPool.Basic
import Mathlib.Algebra.Order.Ring.Finset
import TauCeti.Algebra.Order.Floor.Div
import TauCeti.Data.Fin.PrefixCount

/-!
# Strided two-dimensional max pooling

The max-pooling layers of convolutional networks pool over rectangular windows placed with a fixed
stride. On one axis of length `H`, the window of size `k` and stride `s` of the output position
`i` holds the positions `u` with `s i ≤ u < s i + k`, truncated at the end of the axis. On an
image with `C` channels of size `H × W`, the `kh × kw` window of stride `s` of the output position
`(c, i, j)` is the product of the row window of `i` and the column window of `j`, inside the
channel `c`.

This file describes these windows as a family `TauCeti.strideWindow2d kh kw s` in the sense of
`TauCeti.maxPool`, and computes the largest number of windows containing one position, the
constant `TauCeti.windowOverlap` whose square root is the least `ℓ²` Lipschitz constant of max
pooling (`TauCeti.isLeast_sum_sq_maxPool_sub_maxPool`). For `C ≠ 0` it is the product of the
overlaps of the row and column windows, and on one axis a position lies in at most `⌈k / s⌉`
windows of stride `s ≠ 0`, with equality for some position when the axis and the output are long
enough. So for `s ≠ 0` strided two-dimensional max pooling satisfies
`∑ (maxPool x - maxPool y)² ≤ ⌈kh / s⌉ ⌈kw / s⌉ ∑ (x - y)²`, for every image and output size.

## Main definitions

* `TauCeti.strideWindow k s`: the windows of size `k` and stride `s` on one axis.
* `TauCeti.strideWindow2d kh kw s`: the `kh × kw` windows of stride `s` on each channel of an
  image.

## Main results

* `TauCeti.windowOverlap_strideWindow_le`: on one axis, a position lies in at most `k ⌈/⌉ s`
  windows of size `k` and stride `s ≠ 0`.
* `TauCeti.windowOverlap_strideWindow`: for `s ≠ 0`, the overlap is `k ⌈/⌉ s` when the axis has at
  least `k` positions and there are at least `k ⌈/⌉ s` windows.
* `TauCeti.windowOverlap_strideWindow2d`: for `C ≠ 0`, the overlap of the two-dimensional windows is
  the product of the overlaps of the row and column windows.
* `TauCeti.sum_sq_maxPool_strideWindow2d_sub_maxPool_le`: for `s ≠ 0`, the `ℓ²` bound
  `∑ (maxPool x - maxPool y)² ≤ ⌈kh / s⌉ ⌈kw / s⌉ ∑ (x - y)²` for strided two-dimensional max
  pooling.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §9.3: pooling with
  downsampling by a stride.
-/

public section

open Finset

namespace TauCeti

/-! ### Windows on one axis -/

section OneAxis

variable {H H' : ℕ} {k s : ℕ}

/-- The windows of one-dimensional pooling with window size `k` and stride `s`: the window of the
output position `i : Fin H'` holds the positions `u : Fin H` with `s i ≤ u < s i + k`, truncated
at the end of the axis. -/
def strideWindow (k s : ℕ) (i : Fin H') : Finset (Fin H) :=
  {u | s * (i : ℕ) ≤ u ∧ (u : ℕ) < s * i + k}

theorem strideWindow_def (k s : ℕ) (i : Fin H') :
    strideWindow k s i = ({u | s * (i : ℕ) ≤ u ∧ (u : ℕ) < s * i + k} : Finset (Fin H)) := by
  rw [strideWindow]

@[simp]
theorem mem_strideWindow {i : Fin H'} {u : Fin H} :
    u ∈ strideWindow k s i ↔ s * (i : ℕ) ≤ u ∧ (u : ℕ) < s * i + k := by
  simp [strideWindow]

/-- For a positive stride `s`, the windows of size `k` containing the position `u` are those with
index in `[⌈(u + 1 - k) / s⌉, ⌈(u + 1) / s⌉)`, with truncated subtraction. This counts them. -/
theorem card_filter_mem_strideWindow (hs : s ≠ 0) (u : Fin H) :
    #{i : Fin H' | u ∈ strideWindow k s i} =
      min H' ((u + 1) ⌈/⌉ s) - (u + 1 - k) ⌈/⌉ s := by
  have hs' := Nat.pos_of_ne_zero hs
  rw [← Fin.card_filter_le_val_lt]
  congr 1
  ext i
  rw [mem_filter_univ, mem_filter_univ, mem_strideWindow, ceilDiv_le_iff_le_mul hs',
    (gc_mul_ceilDiv hs').lt_iff_lt]
  omega

/-- For a positive stride `s`, a position lies in at most `⌈k / s⌉ = k ⌈/⌉ s` windows of
size `k`. -/
theorem card_filter_mem_strideWindow_le (hs : s ≠ 0) (u : Fin H) :
    #{i : Fin H' | u ∈ strideWindow k s i} ≤ k ⌈/⌉ s := by
  have h : (u + 1 : ℕ) ⌈/⌉ s ≤ (u + 1 - k + k) ⌈/⌉ s :=
    (gc_mul_ceilDiv (Nat.pos_of_ne_zero hs)).monotone_l (by omega)
  have h' := Nat.add_ceilDiv_le (u + 1 - k) k s
  rw [card_filter_mem_strideWindow hs]
  omega

/-- For a positive stride `s`, the largest number of windows of size `k` containing one position
is at most `⌈k / s⌉ = k ⌈/⌉ s`. -/
theorem windowOverlap_strideWindow_le (hs : s ≠ 0) :
    windowOverlap (strideWindow k s : Fin H' → Finset (Fin H)) ≤ k ⌈/⌉ s :=
  (windowOverlap_le_iff _).2 (card_filter_mem_strideWindow_le hs)

/-- For a positive stride `s`, the bound `windowOverlap_strideWindow_le` is attained when the axis
has at least `k` positions and there are at least `⌈k / s⌉ = k ⌈/⌉ s` windows: the position `k - 1`
lies in the first `k ⌈/⌉ s` windows. -/
theorem windowOverlap_strideWindow (hs : s ≠ 0) (hk : k ≤ H) (hH' : k ⌈/⌉ s ≤ H') :
    windowOverlap (strideWindow k s : Fin H' → Finset (Fin H)) = k ⌈/⌉ s := by
  refine le_antisymm (windowOverlap_strideWindow_le hs) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  refine le_trans (le_of_eq ?_) (card_filter_mem_le_windowOverlap _ (⟨k - 1, by omega⟩ : Fin H))
  rw [card_filter_mem_strideWindow hs]
  simp [Nat.sub_add_cancel hk0, hH']

end OneAxis

/-! ### Windows on a multi-channel image -/

section TwoAxes

variable {C H W H' W' : ℕ} {kh kw s : ℕ}

/-- The windows of two-dimensional max pooling with `kh × kw` windows and stride `s` on each of
`C` channels: the window of the output position `(c, i, j)` holds the positions `(c, u, v)` of
channel `c` with `s i ≤ u < s i + kh` and `s j ≤ v < s j + kw`, truncated at the edges of the
image. -/
def strideWindow2d (kh kw s : ℕ) (k : Fin C × Fin H' × Fin W') :
    Finset (Fin C × Fin H × Fin W) :=
  {k.1} ×ˢ (strideWindow kh s k.2.1 ×ˢ strideWindow kw s k.2.2)

theorem strideWindow2d_def (kh kw s : ℕ) (k : Fin C × Fin H' × Fin W') :
    (strideWindow2d kh kw s k : Finset (Fin C × Fin H × Fin W)) =
      {k.1} ×ˢ (strideWindow kh s k.2.1 ×ˢ strideWindow kw s k.2.2) := by
  rw [strideWindow2d]

@[simp]
theorem mem_strideWindow2d {k : Fin C × Fin H' × Fin W'} {x : Fin C × Fin H × Fin W} :
    x ∈ strideWindow2d kh kw s k ↔
      x.1 = k.1 ∧ x.2.1 ∈ strideWindow kh s k.2.1 ∧ x.2.2 ∈ strideWindow kw s k.2.2 := by
  simp only [strideWindow2d, mem_product, mem_singleton]

/-- The number of two-dimensional windows containing a position is the product of the numbers of
row windows and of column windows containing its coordinates. -/
theorem card_filter_mem_strideWindow2d (x : Fin C × Fin H × Fin W) :
    #{k : Fin C × Fin H' × Fin W' | x ∈ strideWindow2d kh kw s k} =
      #{i : Fin H' | x.2.1 ∈ strideWindow kh s i} *
        #{j : Fin W' | x.2.2 ∈ strideWindow kw s j} := by
  simp_rw [mem_strideWindow2d, ← univ_product_univ]
  rw [filter_product (x.1 = ·) fun p : Fin H' × Fin W' =>
      x.2.1 ∈ strideWindow kh s p.1 ∧ x.2.2 ∈ strideWindow kw s p.2,
    filter_product (x.2.1 ∈ strideWindow kh s ·) (x.2.2 ∈ strideWindow kw s ·), filter_eq,
    ite_eq_left (mem_univ _), card_product, card_product, card_singleton, one_mul]

/-- On an image with at least one channel, the largest number of two-dimensional windows containing
one position is the product of the largest numbers of row windows and of column windows containing
one position. -/
theorem windowOverlap_strideWindow2d [NeZero C] :
    windowOverlap
        (strideWindow2d kh kw s : Fin C × Fin H' × Fin W' → Finset (Fin C × Fin H × Fin W)) =
      windowOverlap (strideWindow kh s : Fin H' → Finset (Fin H)) *
        windowOverlap (strideWindow kw s : Fin W' → Finset (Fin W)) := by
  simp_rw [windowOverlap_def, card_filter_mem_strideWindow2d, ← univ_product_univ,
    sup_product_left, sup_const univ_nonempty, Finset.sup_mul₀, Finset.mul_sup₀]

/-- For a positive stride `s`, the largest number of `kh × kw` windows containing one position is
at most `⌈kh / s⌉ ⌈kw / s⌉`. -/
theorem windowOverlap_strideWindow2d_le (hs : s ≠ 0) :
    windowOverlap
        (strideWindow2d kh kw s : Fin C × Fin H' × Fin W' → Finset (Fin C × Fin H × Fin W)) ≤
      kh ⌈/⌉ s * (kw ⌈/⌉ s) := by
  refine (windowOverlap_le_iff _).2 fun x => ?_
  rw [card_filter_mem_strideWindow2d]
  exact Nat.mul_le_mul (card_filter_mem_strideWindow_le hs _)
    (card_filter_mem_strideWindow_le hs _)

/-- **The `ℓ²` bound of strided two-dimensional max pooling.** For `kh × kw` windows with a
positive stride `s` on each channel, every image size and every output size, the sum of the squares
of the changes of the pooled entries is at most `⌈kh / s⌉ ⌈kw / s⌉` times the sum of the squares of
the changes of the input. -/
theorem sum_sq_maxPool_strideWindow2d_sub_maxPool_le {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (hs : s ≠ 0) (x y : Fin C × Fin H × Fin W → R) :
    ∑ k : Fin C × Fin H' × Fin W',
        (maxPool (strideWindow2d kh kw s) x k - maxPool (strideWindow2d kh kw s) y k) ^ 2 ≤
      (kh ⌈/⌉ s * (kw ⌈/⌉ s) : ℕ) * ∑ i, (x i - y i) ^ 2 :=
  (sum_sq_maxPool_sub_maxPool_le _ x y).trans <| mul_le_mul_of_nonneg_right
    (Nat.mono_cast (windowOverlap_strideWindow2d_le hs)) (sum_nonneg fun _ _ => sq_nonneg _)

end TwoAxes

end TauCeti
