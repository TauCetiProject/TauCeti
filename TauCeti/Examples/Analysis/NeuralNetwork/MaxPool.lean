/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.MaxPool.Deriv
public import TauCeti.Analysis.NeuralNetwork.MaxPool.Strided
import TauCeti.Examples.Analysis.Matrix.SpectralGradient

/-!
# Worked examples: max pooling at a tie, and the overlap of strided windows

The derivative of `TauCeti.maxPool` in `TauCeti.hasFDerivAt_maxPool` needs a unique maximizer in
each nonempty window. Without it the pool need not be differentiable: for one window containing
both positions of `Fin 2`, the pool along `t ↦ (t, 0)` is `max t 0`, which has slopes `1` and
`0` on the two sides of `t = 0`. So max pooling is not differentiable at `x = (0, 0)`, whichever
maximizer a tie-breaking rule picks, and `TauCeti.ae_hasFDerivAt_maxPool` cannot be strengthened to
every `x`.

The least `ℓ²` Lipschitz constant of max pooling is the square root of the largest number
`TauCeti.windowOverlap` of windows containing one position
(`TauCeti.isLeast_sum_sq_maxPool_sub_maxPool`).
For strided two-dimensional windows (`TauCeti.strideWindow2d`) on one channel:

* `2 × 2` windows with stride `2` on a `4 × 4` image do not overlap: the overlap is `1`, and max
  pooling is `1`-Lipschitz in `ℓ²`.
* `2 × 2` windows with stride `1` on a `3 × 3` image all contain the centre: the overlap is `4`, and
  the least `ℓ²` Lipschitz constant is `2`.
* `3 × 3` windows with stride `2`: along each axis a position lies in at most two windows, so the
  overlap is at most `4` and max pooling is `2`-Lipschitz in `ℓ²`, for every image and output size.
  On a `5 × 5` image with a `2 × 2` output the centre lies in all four windows, so the constant `2`
  is the least one there.
-/

public section

open Finset

namespace TauCeti.MaxPoolExamples

/-- A single window containing both positions of `Fin 2`. -/
def window : Unit → Finset (Fin 2) := fun _ => univ

@[simp]
theorem window_apply (k : Unit) : window k = univ :=
  (rfl)

/-- Along the first coordinate axis, the pool of the window `{0, 1}` is `max t 0`. -/
theorem maxPool_window_smul_single (t : ℝ) :
    maxPool window (t • Pi.single 0 1) () = max t 0 := by
  rw [maxPool_apply_of_nonempty window _ univ_nonempty]
  simp only [window_apply, univ_fin2]
  rw [sup'_insert (H := singleton_nonempty _), sup'_singleton]
  simp

/-- **Max pooling is not differentiable at a tie.** -/
theorem not_differentiableAt_maxPool_window :
    ¬DifferentiableAt ℝ (maxPool window : (Fin 2 → ℝ) → Unit → ℝ) 0 := by
  intro h
  -- Restricting to the line `t ↦ t • e₀` and to the single output gives `t ↦ max t 0`.
  have hline :
      DifferentiableAt ℝ (fun t : ℝ => maxPool window (t • (Pi.single 0 1 : Fin 2 → ℝ)) ()) 0 := by
    have hg : DifferentiableAt ℝ (fun t : ℝ => t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 :=
      differentiableAt_id.smul_const _
    have hh : DifferentiableAt ℝ (maxPool window) ((0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
      rwa [zero_smul]
    exact differentiableAt_pi.1 (hh.comp 0 hg) ()
  simp only [maxPool_window_smul_single] at hline
  -- `t ↦ 1 + max t 0` would then be differentiable at `0`.
  exact SpectralGradientExamples.not_differentiableAt_one_add_max_zero
    ((differentiableAt_const (1 : ℝ)).add hline)

/-! ### The overlap of strided windows -/

section Strided

/-- Windows of size `2` and stride `2` on an axis of length `4` do not overlap. -/
theorem windowOverlap_strideWindow_two_two :
    windowOverlap (strideWindow 2 2 : Fin 2 → Finset (Fin 4)) = 1 := by
  refine le_antisymm ((windowOverlap_strideWindow_le (by norm_num)).trans
    (by norm_num [Nat.ceilDiv_eq_add_pred_div])) ?_
  refine le_trans ?_ (card_filter_mem_le_windowOverlap _ (0 : Fin 4))
  simp only [mem_strideWindow]
  decide

/-- Windows of size `2` and stride `1` on an axis of length `3` both contain the middle position. -/
theorem windowOverlap_strideWindow_two_one :
    windowOverlap (strideWindow 2 1 : Fin 2 → Finset (Fin 3)) = 2 := by
  refine le_antisymm ((windowOverlap_strideWindow_le (by norm_num)).trans
    (by norm_num [Nat.ceilDiv_eq_add_pred_div])) ?_
  refine le_trans ?_ (card_filter_mem_le_windowOverlap _ (1 : Fin 3))
  simp only [mem_strideWindow]
  decide

/-- Windows of size `3` and stride `2` on an axis of length `5` both contain the middle position. -/
theorem windowOverlap_strideWindow_three_two :
    windowOverlap (strideWindow 3 2 : Fin 2 → Finset (Fin 5)) = 2 := by
  refine le_antisymm ((windowOverlap_strideWindow_le (by norm_num)).trans
    (by norm_num [Nat.ceilDiv_eq_add_pred_div])) ?_
  refine le_trans ?_ (card_filter_mem_le_windowOverlap _ (2 : Fin 5))
  simp only [mem_strideWindow]
  decide

/-- Max pooling over the non-overlapping `2 × 2` windows of stride `2` on a `4 × 4` image is
`1`-Lipschitz in `ℓ²`, and `1` is the least constant. -/
example : IsLeast {L : ℝ | 0 ≤ L ∧ ∀ x y : Fin 1 × Fin 4 × Fin 4 → ℝ,
    ∑ k : Fin 1 × Fin 2 × Fin 2,
        (maxPool (strideWindow2d 2 2 2) x k - maxPool (strideWindow2d 2 2 2) y k) ^ 2 ≤
      L * ∑ i, (x i - y i) ^ 2} 1 := by
  simpa [windowOverlap_strideWindow2d, windowOverlap_strideWindow_two_two] using
    isLeast_sum_sq_maxPool_sub_maxPool (R := ℝ)
      (strideWindow2d 2 2 2 : Fin 1 × Fin 2 × Fin 2 → Finset (Fin 1 × Fin 4 × Fin 4))

/-- The four `2 × 2` windows of stride `1` on a `3 × 3` image all contain the centre, so the least
squared `ℓ²` Lipschitz constant of max pooling over them is `4`: the least `ℓ²` Lipschitz constant
is `2`. -/
example : IsLeast {L : ℝ | 0 ≤ L ∧ ∀ x y : Fin 1 × Fin 3 × Fin 3 → ℝ,
    ∑ k : Fin 1 × Fin 2 × Fin 2,
        (maxPool (strideWindow2d 2 2 1) x k - maxPool (strideWindow2d 2 2 1) y k) ^ 2 ≤
      L * ∑ i, (x i - y i) ^ 2} 4 := by
  have h := isLeast_sum_sq_maxPool_sub_maxPool (R := ℝ)
    (strideWindow2d 2 2 1 : Fin 1 × Fin 2 × Fin 2 → Finset (Fin 1 × Fin 3 × Fin 3))
  rw [windowOverlap_strideWindow2d, windowOverlap_strideWindow_two_one] at h
  norm_num at h
  exact h

/-- Max pooling over `3 × 3` windows of stride `2` is `2`-Lipschitz in `ℓ²`, for every number of
channels, image size and output size: a position lies in at most two windows along each axis. -/
example {C H W H' W' : ℕ} (x y : Fin C × Fin H × Fin W → ℝ) :
    ∑ k : Fin C × Fin H' × Fin W',
        (maxPool (strideWindow2d 3 3 2) x k - maxPool (strideWindow2d 3 3 2) y k) ^ 2 ≤
      4 * ∑ i, (x i - y i) ^ 2 := by
  simpa [Nat.ceilDiv_eq_add_pred_div] using
    sum_sq_maxPool_strideWindow2d_sub_maxPool_le (H' := H') (W' := W') (kh := 3) (kw := 3)
      two_ne_zero x y

/-- On a `5 × 5` image with a `2 × 2` output, the centre lies in all four `3 × 3` windows of
stride `2`, so `4` is the least squared `ℓ²` Lipschitz constant there. -/
example : IsLeast {L : ℝ | 0 ≤ L ∧ ∀ x y : Fin 1 × Fin 5 × Fin 5 → ℝ,
    ∑ k : Fin 1 × Fin 2 × Fin 2,
        (maxPool (strideWindow2d 3 3 2) x k - maxPool (strideWindow2d 3 3 2) y k) ^ 2 ≤
      L * ∑ i, (x i - y i) ^ 2} 4 := by
  have h := isLeast_sum_sq_maxPool_sub_maxPool (R := ℝ)
    (strideWindow2d 3 3 2 : Fin 1 × Fin 2 × Fin 2 → Finset (Fin 1 × Fin 5 × Fin 5))
  rw [windowOverlap_strideWindow2d, windowOverlap_strideWindow_three_two] at h
  norm_num at h
  exact h

end Strided

end TauCeti.MaxPoolExamples
