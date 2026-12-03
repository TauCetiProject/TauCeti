/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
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

* `ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`: linear growth of the derivative.
* `ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`: quadratic growth of the function.
* `ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le`: for a real function, the
  symmetric second difference `f (x + h) + f (x - h) - 2 f x` is at most `C ‖h‖²` in absolute
  value, by the descent lemma `TauCeti.le_add_fderiv_add_of_lipschitz` at `±h`.
* `ContDiff.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le`: if the second derivative is
  `α`-Hölder with constant `H` on the closed ball of radius `‖h‖` about `x`, the symmetric second
  difference differs from `D²f(x)(h, h)` by at most `H ‖h‖^(2 + α)`. Applying the first-order
  Hölder remainder bound `HolderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt` to `Df` at
  `x ± s h`, the derivative of `s ↦ f (x + s h) + f (x - s h) - s² D²f(x)(h, h)` is at most
  `2 H ‖h‖^(2 + α) s` on `[0, 1]`, and the mean value inequality integrates this bound.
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

/-- The derivative of `s ↦ f (x + s h) + f (x - s h) - s² D²f(x)(h, h)` is at most
`2 H ‖h‖^(2 + α) s` on `[0, 1]` when `D²f` is `α`-Hölder with constant `H` on the closed ball of
radius `‖h‖` about `x`. -/
private theorem _root_.ContDiff.norm_fderiv_add_smul_sub_fderiv_sub_smul_sub_le
    (hf : ContDiff ℝ 2 f) (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 f) (Metric.closedBall x ‖h‖))
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖fderiv ℝ f (x + s • h) h - fderiv ℝ f (x - s • h) h -
        (2 * s) • fderiv ℝ (fderiv ℝ f) x h h‖ ≤ 2 * H * ‖h‖ ^ (2 + (α : ℝ)) * s := by
  set D := fderiv ℝ (fderiv ℝ f) x
  have hd₂ : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  -- The first-order remainder of `Df` at `x` is at most `H ‖w‖^(1 + α)` for `‖w‖ ≤ ‖h‖`.
  have hR (w : E) (hw : ‖w‖ ≤ ‖h‖) :
      ‖fderiv ℝ f (x + w) - fderiv ℝ f x - D w‖ ≤ H * ‖w‖ ^ (1 + (α : ℝ)) :=
    HolderOnWith.norm_image_sub_sub_le_of_hasFDerivWithinAt
      ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two f).2 hH)
      (fun y _ ↦ (hd₂ y).hasFDerivAt.hasFDerivWithinAt)
      ((convex_closedBall x ‖h‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg h))
        (by simpa using hw))
  have hsh : ‖s • h‖ = s * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hs₀]
  have hle : ‖s • h‖ ≤ ‖h‖ := by rw [hsh]; exact mul_le_of_le_one_left (norm_nonneg h) hs₁
  have hpow : ‖s • h‖ ^ (1 + (α : ℝ)) * ‖h‖ ≤ ‖h‖ ^ (2 + (α : ℝ)) * s := by
    have e₁ : s ^ (1 + (α : ℝ)) = s * s ^ (α : ℝ) := by
      rw [Real.rpow_add' hs₀ (by positivity), Real.rpow_one]
    have e₂ : ‖h‖ ^ (2 + (α : ℝ)) = ‖h‖ ^ (1 + (α : ℝ)) * ‖h‖ := by
      rw [show (2 + (α : ℝ)) = (1 + α) + 1 by ring,
        Real.rpow_add' (norm_nonneg h) (by positivity), Real.rpow_one]
    rw [hsh, Real.mul_rpow hs₀ (norm_nonneg h), e₁, e₂]
    have : s ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hs₀ hs₁ α.coe_nonneg
    have h0 : 0 ≤ ‖h‖ ^ (1 + (α : ℝ)) * ‖h‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hs₀ h0)]
  -- The difference is the remainder at `s h` minus the remainder at `-(s h)`, applied to `h`.
  have heq : fderiv ℝ f (x + s • h) h - fderiv ℝ f (x - s • h) h - (2 * s) • D h h =
      (fderiv ℝ f (x + s • h) - fderiv ℝ f x - D (s • h)) h -
        (fderiv ℝ f (x + -(s • h)) - fderiv ℝ f x - D (-(s • h))) h := by
    simp only [sub_apply, map_smul, map_neg, smul_apply, neg_apply, ← sub_eq_add_neg]
    module
  rw [heq]
  calc _ ≤ ‖fderiv ℝ f (x + s • h) - fderiv ℝ f x - D (s • h)‖ * ‖h‖ +
        ‖fderiv ℝ f (x + -(s • h)) - fderiv ℝ f x - D (-(s • h))‖ * ‖h‖ :=
        (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ H * ‖s • h‖ ^ (1 + (α : ℝ)) * ‖h‖ + H * ‖-(s • h)‖ ^ (1 + (α : ℝ)) * ‖h‖ := by
        gcongr
        · exact hR _ hle
        · exact hR _ (by rwa [norm_neg])
    _ ≤ _ := by
        rw [norm_neg]
        nlinarith [mul_le_mul_of_nonneg_left hpow H.coe_nonneg]

/-- **Second-order Taylor bound for a Hölder second derivative.** If `f` is `C²` and its second
derivative is `α`-Hölder with constant `H` on the closed ball of radius `‖h‖` about `x`, then the
symmetric second difference `f (x + h) + f (x - h) - 2 f x` differs from `D²f(x)(h, h)` by at most
`H ‖h‖^(2 + α)`. -/
theorem _root_.ContDiff.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le (hf : ContDiff ℝ 2 f)
    (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 f) (Metric.closedBall x ‖h‖)) :
    ‖f (x + h) + f (x - h) - (2 : ℝ) • f x - iteratedFDeriv ℝ 2 f x ![h, h]‖ ≤
      H * ‖h‖ ^ (2 + (α : ℝ)) := by
  set D := fderiv ℝ (fderiv ℝ f) x
  have hd₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  -- The function `ψ` vanishes at `0` and is the error term at `1`.
  set ψ : ℝ → F := fun s ↦ f (x + s • h) + f (x - s • h) - (2 : ℝ) • f x - (s ^ 2) • D h h
  have hψ (s : ℝ) : HasDerivAt ψ
      (fderiv ℝ f (x + s • h) h - fderiv ℝ f (x - s • h) h - (2 * s) • D h h) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ f (x + s • h)) (fderiv ℝ f (x + s • h) h) s := by
      simpa [Function.comp_def] using (hd₁ _).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const h).const_add x)
    have h₂ : HasDerivAt (fun s : ℝ ↦ f (x - s • h)) (-fderiv ℝ f (x - s • h) h) s := by
      simpa [Function.comp_def] using (hd₁ _).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const h).const_sub x)
    have h₃ : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • D h h) ((2 * s) • D h h) s := by
      simpa using (hasDerivAt_pow 2 s).smul_const (D h h)
    convert ((h₁.add h₂).sub_const ((2 : ℝ) • f x)).sub h₃ using 1
    simp only [sub_eq_add_neg]
  have key := norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left zero_le_one
    (fun s _ ↦ (hψ s).hasDerivWithinAt) (C := 2 * H * ‖h‖ ^ (2 + (α : ℝ))) (n := 1)
    fun s hs ↦ by
      simpa using hf.norm_fderiv_add_smul_sub_fderiv_sub_smul_sub_le hH hs.1 hs.2.le
  have hψ₀ : ψ 0 = 0 := by simp [ψ, two_smul]
  have hψ₁ : ψ 1 = f (x + h) + f (x - h) - (2 : ℝ) • f x - D h h := by simp [ψ]
  rw [iteratedFDeriv_two_apply]
  simpa [hψ₀, hψ₁] using key.trans_eq (by push_cast; ring)

end HolderSecondDerivative

end TauCeti
