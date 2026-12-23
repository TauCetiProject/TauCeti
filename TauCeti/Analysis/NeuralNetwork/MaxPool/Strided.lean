/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Analysis.NeuralNetwork.MaxPool.Basic
import TauCeti.Algebra.Order.Floor.Div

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
pooling (`TauCeti.isLeast_sum_sq_maxPool_sub_maxPool`). It is the product of the overlaps of the
row and column windows, and on one axis a position lies in at most `⌈k / s⌉` windows of stride
`s ≥ 1`. So strided two-dimensional max pooling satisfies
`∑ (maxPool x - maxPool y)² ≤ ⌈kh / s⌉ ⌈kw / s⌉ ∑ (x - y)²`, for every image and output size.

## Main definitions

* `TauCeti.strideWindow k s`: the windows of size `k` and stride `s` on one axis.
* `TauCeti.strideWindow2d kh kw s`: the `kh × kw` windows of stride `s` on each channel of an
  image.

## Main results

* `TauCeti.windowOverlap_strideWindow_le`: on one axis, a position lies in at most `k ⌈/⌉ s`
  windows of size `k` and stride `s ≥ 1`.
* `TauCeti.windowOverlap_strideWindow2d`: the overlap of the two-dimensional windows is the product
  of the overlaps of the row and column windows.
* `TauCeti.sum_sq_maxPool_strideWindow2d_sub_maxPool_le`: the `ℓ²` bound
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

@[simp]
theorem mem_strideWindow {i : Fin H'} {u : Fin H} :
    u ∈ strideWindow k s i ↔ s * (i : ℕ) ≤ u ∧ (u : ℕ) < s * i + k := by
  simp [strideWindow]

/-- For a positive stride `s`, a position lies in at most `⌈k / s⌉ = k ⌈/⌉ s` windows of
size `k`. -/
theorem card_filter_mem_strideWindow_le (hs : s ≠ 0) (u : Fin H) :
    #{i : Fin H' | u ∈ strideWindow k s i} ≤ k ⌈/⌉ s := by
  set A : Finset (Fin H') := {i | u ∈ strideWindow k s i}
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  -- The windows containing `u` have consecutive indices `m, m + 1, …`, and their starting points
  -- `s m ≤ s i ≤ u < s m + k` lie in an interval of length `k`.
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image (fun i => (i : ℕ)) hA
  have hm' : (u : ℕ) < s * m + k := (mem_strideWindow.1 (mem_filter.1 hm).2).2
  have hmaps : ∀ i ∈ A, (i : ℕ) ∈ Ico (m : ℕ) (m + k ⌈/⌉ s) := fun i hi => by
    have hi' : s * (i : ℕ) ≤ u := (mem_strideWindow.1 (mem_filter.1 hi).2).1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmin i hi)
    have hdk : s * d < k := by rw [hd, Nat.mul_add] at hi'; omega
    have hd' : d + 1 ≤ k ⌈/⌉ s := by
      rw [Nat.le_ceilDiv_iff_mul_lt (Nat.pos_of_ne_zero hs), Nat.add_mul, Nat.one_mul,
        Nat.mul_comm]
      omega
    rw [mem_Ico]
    omega
  calc #A ≤ #(Ico (m : ℕ) (m + k ⌈/⌉ s)) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) hmaps Fin.val_injective.injOn
    _ = k ⌈/⌉ s := by simp

/-- For a positive stride `s`, the largest number of windows of size `k` containing one position
is at most `⌈k / s⌉ = k ⌈/⌉ s`. -/
theorem windowOverlap_strideWindow_le (hs : s ≠ 0) :
    windowOverlap (strideWindow k s : Fin H' → Finset (Fin H)) ≤ k ⌈/⌉ s :=
  (windowOverlap_le_iff _).2 (card_filter_mem_strideWindow_le hs)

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
  rw [← one_mul (_ * _), ← card_singleton x.1, ← card_product, ← card_product]
  congr 1
  ext ⟨c, i, j⟩
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_strideWindow2d]
  tauto

/-- On an image with at least one channel, the largest number of two-dimensional windows containing
one position is the product of the largest numbers of row windows and of column windows containing
one position. -/
theorem windowOverlap_strideWindow2d [NeZero C] :
    windowOverlap
        (strideWindow2d kh kw s : Fin C × Fin H' × Fin W' → Finset (Fin C × Fin H × Fin W)) =
      windowOverlap (strideWindow kh s : Fin H' → Finset (Fin H)) *
        windowOverlap (strideWindow kw s : Fin W' → Finset (Fin W)) := by
  refine le_antisymm ((windowOverlap_le_iff _).2 fun x => ?_) ?_
  · rw [card_filter_mem_strideWindow2d]
    exact Nat.mul_le_mul (card_filter_mem_le_windowOverlap _ _)
      (card_filter_mem_le_windowOverlap _ _)
  cases isEmpty_or_nonempty (Fin H)
  · simp
  cases isEmpty_or_nonempty (Fin W)
  · simp
  -- A position whose row and column each lie in the most windows attains the product.
  obtain ⟨u, hu⟩ := exists_card_filter_mem_eq_windowOverlap
    (strideWindow kh s : Fin H' → Finset (Fin H))
  obtain ⟨v, hv⟩ := exists_card_filter_mem_eq_windowOverlap
    (strideWindow kw s : Fin W' → Finset (Fin W))
  rw [← hu, ← hv,
    ← card_filter_mem_strideWindow2d (kh := kh) (kw := kw) (s := s) ((0 : Fin C), u, v)]
  exact card_filter_mem_le_windowOverlap _ _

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
