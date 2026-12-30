/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Growth of functions with a bounded second derivative

Let `f` be a `C²` map on a real normed space whose second derivative is bounded by `C`. By the
mean value inequality its derivative grows at most linearly,
`‖f' x‖ ≤ ‖f' 0‖ + C ‖x‖`, and the function itself at most quadratically,
`‖f x‖ ≤ ‖f 0‖ + ‖f' 0‖ ‖x‖ + C ‖x‖²`. Such bounds give the integrability of `f`, `f'` and their
compositions with linear maps against measures with finite second moments, for instance Gaussian
measures.

## Main results

* `ContDiffOn.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le`: the bound
  `(C / 2) ‖y - x‖²` for the first-order Taylor remainder on an open convex set on which the second
  derivative is at most `C`.
* `ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`: linear growth of the derivative.
* `ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`: quadratic growth of the function.
* `ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le`: for a real function, the
  symmetric second difference `f (x + h) + f (x - h) - 2 f x` is at most `C ‖h‖²` in absolute
  value, by the descent lemma `TauCeti.le_add_fderiv_add_of_lipschitz` at `±h`.
-/

public section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : E → F} {C : ℝ} in
/-- **First-order Taylor formula with a bound on the second derivative.** Let `f` be `C²` on an
open convex set `s`, with second derivative bounded by `C` on `s`. Then
`‖f y - f x - Df(x) (y - x)‖ ≤ (C / 2) ‖y - x‖ ^ 2` for `x, y ∈ s`. -/
theorem _root_.ContDiffOn.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le {s : Set E}
    (hf : ContDiffOn 𝕜 2 f s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (hC : ∀ z ∈ s, ‖iteratedFDeriv 𝕜 2 f z‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ C / 2 * ‖y - x‖ ^ 2 := by
  have hat (z : E) (hz : z ∈ s) : ContDiffAt 𝕜 2 f z := hf.contDiffAt (hs.mem_nhds hz)
  -- The derivative of `f` is `C`-Lipschitz on `s`.
  have h := hconv.norm_image_sub_sub_le_of_norm_fderiv_sub_le
    (fun z hz ↦ (hat z hz).differentiableAt two_ne_zero)
    (fun z hz ↦ hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hat w hw).hasFDerivAt_fderiv le_rfl).differentiableAt)
      (fun w hw ↦ (norm_fderiv_fderiv f w).trans_le (hC w hw)) hx hz) hx hy
  rwa [sub_self, norm_zero, zero_add, mul_assoc, ← pow_two] at h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {C : ℝ}

/-- A bounded second derivative makes the first derivative grow at most linearly. -/
theorem _root_.ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + C * ‖x‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt)
    (fun y _ ↦ (norm_fderiv_fderiv f y).trans_le (hf₂ y)) (Set.mem_univ 0) (Set.mem_univ x)
  calc ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ f x - fderiv ℝ f 0‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by simpa using h

/-- A bounded second derivative makes the function grow at most quadratically. -/
theorem _root_.ContDiff.norm_le_of_norm_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + ‖fderiv ℝ f 0‖ * ‖x‖ + C * ‖x‖ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.differentiable (by norm_num)) y) (C := ‖fderiv ℝ f 0‖ + C * ‖x‖)
    (fun y hy ↦ (hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf₂ y).trans
      (by gcongr; simpa using hy))
    (x := 0) (y := x) (Metric.mem_closedBall_self (norm_nonneg x)) (by simp)
  simp only [sub_zero] at h
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by nlinarith [h]

/-- One side of the symmetric second difference bound. -/
private theorem _root_.ContDiff.add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x h : E) :
    f (x + h) + f (x - h) - 2 * f x ≤ C * ‖h‖ ^ 2 := by
  have hd (y : E) : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  -- The derivative of `f` is `C`-Lipschitz.
  have hlip (y : E) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hf.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt)
      (fun z _ ↦ (norm_fderiv_fderiv f z).trans_le (hf₂ z)) (Set.mem_univ x) (Set.mem_univ y)
  have h₁ := le_add_fderiv_add_of_lipschitz (h := h) (fun y _ ↦ hd y) (fun y _ ↦ hlip y)
  have h₂ := le_add_fderiv_add_of_lipschitz (h := -h) (fun y _ ↦ hd y) (fun y _ ↦ hlip y)
  rw [map_neg, norm_neg, ← sub_eq_add_neg] at h₂
  linarith

/-- A bounded second derivative bounds the symmetric second difference of a real function:
`|f (x + h) + f (x - h) - 2 f x| ≤ C ‖h‖²`. -/
theorem _root_.ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x h : E) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ C * ‖h‖ ^ 2 := by
  have h₁ := hf.add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le hf₂ x h
  have h₂ := ContDiff.add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le (f := -f) hf.neg
    (fun y ↦ by rw [iteratedFDeriv_neg_apply, norm_neg]; exact hf₂ y) x h
  simp only [Pi.neg_apply] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

end TauCeti
