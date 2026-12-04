/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation

/-!
# Second-order bounds from the second derivative

Let `f` be a `C²` map on a real normed space whose second derivative is bounded by `C`. By the
mean value inequality its derivative grows at most linearly,
`‖f' x‖ ≤ ‖f' 0‖ + C ‖x‖`, and the function itself at most quadratically,
`‖f x‖ ≤ ‖f 0‖ + ‖f' 0‖ ‖x‖ + C ‖x‖²`. Such bounds give the integrability of `f`, `f'` and their
compositions with linear maps against measures with finite second moments, for instance Gaussian
measures.

If instead the second derivative is `α`-Hölder with constant `H` near `x`, the symmetric second
difference `f (x + h) + f (x - h) - 2 f x` equals `D²f(x)(h, h)` up to `2 H ‖h‖^(2 + α)`. Comparing
second differences at two scales then bounds Hölder constants of Hessians from below.

## Main results

* `ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`: linear growth of the derivative.
* `ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`: quadratic growth of the function.
* `ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le`: for a real function, the
  symmetric second difference `f (x + h) + f (x - h) - 2 f x` is at most `C ‖h‖²` in absolute
  value, by the descent lemma `TauCeti.le_add_fderiv_add_of_lipschitz` at `±h`.
* `ContDiff.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le`: if the second derivative is
  `α`-Hölder with constant `H` on the closed ball of radius `‖h‖` about `x`, the symmetric second
  difference differs from `D²f(x)(h, h)` by at most `2 H ‖h‖^(2 + α)`. This adds the second-order
  Taylor bounds `HolderOnWith.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt` at `±h`, whose
  first-order terms cancel.
-/

public section

namespace TauCeti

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

section HolderSecondDerivative

open NNReal

variable {H α : ℝ≥0} {x h : E}

/-- **Second-order Taylor bound for a Hölder second derivative.** If `f` is `C²` and its second
derivative is `α`-Hölder with constant `H` on the closed ball of radius `‖h‖` about `x`, then the
symmetric second difference `f (x + h) + f (x - h) - 2 f x` differs from `D²f(x)(h, h)` by at most
`2 H ‖h‖^(2 + α)`. -/
theorem _root_.ContDiff.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 f) (Metric.closedBall x ‖h‖)) :
    ‖f (x + h) + f (x - h) - (2 : ℝ) • f x - iteratedFDeriv ℝ 2 f x ![h, h]‖ ≤
      2 * H * ‖h‖ ^ (2 + (α : ℝ)) := by
  have hd₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  -- The second-order Taylor bound at `x` along `w = ±h`.
  have hT (w : E) (hw : ‖w‖ ≤ ‖h‖) := HolderOnWith.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt
    ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two f).2 hH)
    (fun y _ ↦ (hd₁ y).hasFDerivAt.hasFDerivWithinAt)
    (fun y _ ↦ (hd₂ y).hasFDerivAt.hasFDerivWithinAt)
    ((convex_closedBall x ‖h‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg h))
      (by simpa using hw))
  have h₁ := hT h le_rfl
  have h₂ := hT (-h) (norm_neg h).le
  rw [norm_neg] at h₂
  -- Adding the two expansions, the first-order terms cancel and the second-order terms add up.
  have heq : f (x + h) + f (x - h) - (2 : ℝ) • f x - iteratedFDeriv ℝ 2 f x ![h, h] =
      (f (x + h) - f x - fderiv ℝ f x h - (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x h h) +
        (f (x + -h) - f x - fderiv ℝ f x (-h) -
          (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x (-h) (-h)) := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
      neg_apply, neg_neg, ← sub_eq_add_neg]
    module
  rw [heq, two_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end HolderSecondDerivative

end TauCeti
