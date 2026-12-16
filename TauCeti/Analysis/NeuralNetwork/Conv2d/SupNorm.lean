/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Gradient
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Fintype.Order

/-!
# The sup-norm operator norm of a convolution layer

Give images and output arrays the sup norm of Mathlib's function types, the largest absolute
value of an entry. Each entry of `conv2d s p W x` in output channel `o` is a combination of at
most `C kh kw` entries of the zero-extended input with the coefficients `W o c a b`, so the layer
is bounded with constant the largest absolute row sum

  `L = ⨆ o, ∑ c, ∑ a, ∑ b, |W o c a b|`,

the sup-norm (`ℓ∞`) operator norm of a matrix. This file proves that bound for every stride,
padding, kernel size, image size and output size, and that `L` is attained when some output
window lies inside the image: then the input which, on that window, is the sign pattern of the
heaviest row of `W` has norm at most `1` and output norm `L`. So under that condition `L` is the
operator norm of the layer for the sup norms. Without it the bound can be strict: a tap that
reads outside the image always reads `0`.

## Main results

* `TauCeti.norm_conv2d_le`: `‖conv2d s p W x‖ ≤ (⨆ o, ∑ c, ∑ a, ∑ b, ‖W o c a b‖) * ‖x‖`, over any
  seminormed ring.
* `TauCeti.norm_conv2d_le_and_attained`: for real arrays, the bound with constant `L`, and an
  input `x` with `‖x‖ ≤ 1` and `‖conv2d s p W x‖ = L` when the window of some output position
  `(i, j)` lies inside the image.
-/

public section

open Finset

namespace TauCeti

variable {O C kh kw h w oh ow : ℕ}

/-- The largest absolute row sum of a kernel is nonnegative. -/
private theorem iSup_sum_norm_nonneg {E : Type*} [SeminormedAddGroup E]
    (W : Fin O → Fin C → Fin kh → Fin kw → E) :
    0 ≤ ⨆ o, ∑ c, ∑ a, ∑ b, ‖W o c a b‖ :=
  Real.iSup_nonneg fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => norm_nonneg _

/-- **The sup-norm bound of a convolution layer.** In the sup norms on arrays, the convolution
layer with stride `s` and padding `p` is bounded by the largest row sum
`⨆ o, ∑ c, ∑ a, ∑ b, ‖W o c a b‖` of the norms of the kernel entries, for every output size. -/
theorem norm_conv2d_le {R : Type*} [NonUnitalSeminormedRing R] (s p : ℕ)
    (W : Fin O → Fin C → Fin kh → Fin kw → R) (x : Fin C → Fin h → Fin w → R) :
    ‖(conv2d s p W x : Fin O → Fin oh → Fin ow → R)‖ ≤
      (⨆ o, ∑ c, ∑ a, ∑ b, ‖W o c a b‖) * ‖x‖ := by
  have hL := iSup_sum_norm_nonneg W
  have h0 := mul_nonneg hL (norm_nonneg x)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun o => (pi_norm_le_iff_of_nonneg h0).2 fun i =>
    (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  calc ‖conv2d s p W x o i j‖
      ≤ ∑ c, ∑ a, ∑ b, ‖W o c a b‖ * ‖x‖ := by
        rw [conv2d_apply]
        refine (norm_sum_le _ _).trans <| sum_le_sum fun c _ => (norm_sum_le _ _).trans <|
          sum_le_sum fun a _ => (norm_sum_le _ _).trans <| sum_le_sum fun b _ => ?_
        exact (norm_mul_le _ _).trans <|
          mul_le_mul_of_nonneg_left (norm_padRead_le x c _ _) (norm_nonneg _)
    _ = (∑ c, ∑ a, ∑ b, ‖W o c a b‖) * ‖x‖ := by simp only [sum_mul]
    _ ≤ (⨆ o, ∑ c, ∑ a, ∑ b, ‖W o c a b‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun o => ∑ c, ∑ a, ∑ b, ‖W o c a b‖) (Finite.bddAbove_range _) o)
          (norm_nonneg x)

/-- A row of the kernel is attained by its sign pattern: if the window of the output position
`(i, j)` lies inside the image, the input equal to `sign (W o c a b)` at the position
`(s i + a - p, s j + b - p)` read by the tap `(c, a, b)`, and `0` elsewhere, has norm at most `1`,
and the layer sends it to `∑ c, ∑ a, ∑ b, |W o c a b|` at `(o, i, j)`. -/
private theorem exists_norm_le_one_conv2d_apply_eq (s p : ℕ)
    (W : Fin O → Fin C → Fin kh → Fin kw → ℝ) (o : Fin O) (i : Fin oh) (j : Fin ow)
    (hi : p ≤ s * (i : ℕ) ∧ s * (i : ℕ) + kh ≤ h + p)
    (hj : p ≤ s * (j : ℕ) ∧ s * (j : ℕ) + kw ≤ w + p) :
    ∃ x : Fin C → Fin h → Fin w → ℝ, ‖x‖ ≤ 1 ∧
      conv2d s p W x o i j = ∑ c, ∑ a, ∑ b, |W o c a b| := by
  -- The input reads the sign pattern of row `o` of the kernel, shifted to the window of `(i, j)`.
  refine ⟨fun c u v => SignType.sign
    (padRead (W o) c ((u : ℤ) + p - s * i) ((v : ℤ) + p - s * j)), ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy (padRead (W o) c ((u : ℤ) + p - s * i) ((v : ℤ) + p - s * j)) 0
      with hr | hr | hr <;> simp [hr]
  · rw [conv2d_apply]
    refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    -- The tap `(c, a, b)` reads the image at `(u, v)`, inside the image by the window condition.
    have ha := a.isLt
    have hb := b.isLt
    let u : Fin h := ⟨s * i + a - p, by omega⟩
    let v : Fin w := ⟨s * j + b - p, by omega⟩
    have hu : (s : ℤ) * i + a - p = u := by simp only [u]; omega
    have hv : (s : ℤ) * j + b - p = v := by simp only [v]; omega
    have hua : (u : ℤ) + p - s * i = a := by rw [← hu]; ring
    have hvb : (v : ℤ) + p - s * j = b := by rw [← hv]; ring
    rw [hu, hv, padRead_coe, hua, hvb, padRead_coe, self_mul_sign]

/-- **The sup-norm operator norm of a convolution layer.** Let
`L = ⨆ o, ∑ c, ∑ a, ∑ b, |W o c a b|` be the largest absolute row sum of the real kernel `W`.
For every stride `s`, padding `p` and output size, `‖conv2d s p W x‖ ≤ L ‖x‖` for every image `x`
in the sup norms. If moreover some output row index `i` has `p ≤ s i` and `s i + kh ≤ h + p`, and
some output column index `j` has `p ≤ s j` and `s j + kw ≤ w + p` (the window of `(i, j)` lies
inside the image), then some `x` with `‖x‖ ≤ 1` has `‖conv2d s p W x‖ = L`, so `L` is the
operator norm of the layer. -/
theorem norm_conv2d_le_and_attained (s p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → ℝ) :
    (∀ x : Fin C → Fin h → Fin w → ℝ,
        ‖(conv2d s p W x : Fin O → Fin oh → Fin ow → ℝ)‖ ≤
          (⨆ o, ∑ c, ∑ a, ∑ b, |W o c a b|) * ‖x‖) ∧
      ((∃ i : Fin oh, p ≤ s * (i : ℕ) ∧ s * (i : ℕ) + kh ≤ h + p) →
        (∃ j : Fin ow, p ≤ s * (j : ℕ) ∧ s * (j : ℕ) + kw ≤ w + p) →
        ∃ x : Fin C → Fin h → Fin w → ℝ, ‖x‖ ≤ 1 ∧
          ‖(conv2d s p W x : Fin O → Fin oh → Fin ow → ℝ)‖ =
            ⨆ o, ∑ c, ∑ a, ∑ b, |W o c a b|) := by
  have hbound : ∀ x : Fin C → Fin h → Fin w → ℝ,
      ‖(conv2d s p W x : Fin O → Fin oh → Fin ow → ℝ)‖ ≤
        (⨆ o, ∑ c, ∑ a, ∑ b, |W o c a b|) * ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_conv2d_le s p W
  refine ⟨hbound, fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
  cases isEmpty_or_nonempty (Fin O) with
  | inl hO =>
    -- With no output channel both sides are `0`.
    exact ⟨0, by simp, by simp⟩
  | inr hO =>
    -- Otherwise the heaviest row `o` attains the supremum, and its sign pattern attains `L`.
    obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun o => ∑ c, ∑ a, ∑ b, |W o c a b|)
    obtain ⟨x, hx, hxo⟩ := exists_norm_le_one_conv2d_apply_eq s p W o i j hi hj
    refine ⟨x, hx, le_antisymm ((hbound x).trans ?_) ?_⟩
    · have := iSup_sum_norm_nonneg W
      simp only [Real.norm_eq_abs] at this
      exact mul_le_of_le_one_right this hx
    · rw [← ho, ← hxo]
      exact (Real.le_norm_self _).trans <|
        (norm_le_pi_norm _ j).trans <| (norm_le_pi_norm _ i).trans (norm_le_pi_norm _ o)

end TauCeti
