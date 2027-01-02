/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Functions with a bounded second derivative

Let `f` be a `C²` map on a real normed space whose second derivative is bounded by `C`. By the
mean value inequality its derivative grows at most linearly,
`‖f' x‖ ≤ ‖f' 0‖ + C ‖x‖`, and the function itself at most quadratically,
`‖f x‖ ≤ ‖f 0‖ + ‖f' 0‖ ‖x‖ + C ‖x‖²`. Such bounds give the integrability of `f`, `f'` and their
compositions with linear maps against measures with finite second moments, for instance Gaussian
measures. If `f` is also bounded, by `A`, then its derivative is bounded by `√(2 A C)`: this is
Landau's inequality on the whole space, for which it is enough that `f` and its derivative are
differentiable. More generally, if `f` is differentiable, `‖f‖ ≤ A` and `f'` is `L`-Lipschitz, then
`‖f'‖ ≤ √(2 A L)`. In the literature `√2` is shown to be the best constant for functions on `ℝ`, and
`2` the best one for functions on a half-line. That these constants are best is not proved here.

## Main results

* `Convex.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le`: the bound
  `(C / 2) ‖y - x‖²` for the Taylor remainder on a convex set where `f` and its derivative
  are differentiable and the second derivative has norm at most `C`.
  `ContDiffOn.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le` gives the open-set `C²` case.
* `ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`: linear growth of the derivative.
* `ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`: quadratic growth of the function.
* `ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le`: for a real function, the
  symmetric second difference `f (x + h) + f (x - h) - 2 f x` is at most `C ‖h‖²` in absolute
  value, by the descent lemma `TauCeti.le_add_fderiv_add_of_lipschitz` at `±h`.
* `Differentiable.norm_fderiv_le_sqrt_two_mul_of_lipschitzWith`: the bound
  `‖f' x‖ ≤ √(2 A L)` for `f` differentiable with `‖f‖ ≤ A` and `f'` `L`-Lipschitz on the whole
  space.
* `Differentiable.norm_fderiv_le_sqrt_two_mul`: Landau's inequality `‖f' x‖ ≤ √(2 A B)` for `f`
  and `f'` differentiable, `‖f‖ ≤ A` and `‖f''‖ ≤ B` on the whole space.

## References

* E. Landau, *Einige Ungleichungen für zweimal differentiierbare Funktionen*, Proc. London Math.
  Soc. (2) 13 (1914), 43–49: the inequality with `√2` at the midpoint of an interval of length at
  least `2 √2`, for `A = B = 1`, is in the proof of Satz 4 (pp. 45–46). The proof of Satz 5
  (pp. 46–47) gives, for every `ε > 0`, a `C²` function on `ℝ` with `|f| ≤ 1`, `|f''| ≤ 1` and
  `|f' 0| ≥ √2 - ε`. Satz 1 and Satz 2 (pp. 44–45) are the bound `2` on intervals of length at
  least `2`, and its sharpness.
* E. Landau, *Die Ungleichungen für zweimal differentiierbare Funktionen*, Danske Vid. Selsk.
  Mat.-Fys. Medd. 6, no. 10 (1925), Einleitung, 1) and 2): for long enough intervals, the constant
  `2` on the whole interval and `√2` at its midpoint.
-/

public section

open scoped NNReal

namespace TauCeti

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : E → F} {C : ℝ} {s : Set E}

/-- A bound on the second derivative controls the first-order Taylor remainder on a convex
set. Both derivatives are taken in the ambient space, including at boundary points. -/
theorem _root_.Convex.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le (hconv : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt 𝕜 f z) (hf' : ∀ z ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 f) z)
    (hC : ∀ z ∈ s, ‖iteratedFDeriv 𝕜 2 f z‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ C / 2 * ‖y - x‖ ^ 2 := by
  -- The derivative of `f` is `C`-Lipschitz on `s`.
  have h := hconv.norm_image_sub_sub_le_of_norm_fderiv_sub_le hf
    (fun z hz ↦ hconv.norm_image_sub_le_of_norm_fderiv_le hf'
      (fun w hw ↦ (norm_fderiv_fderiv f w).trans_le (hC w hw)) hx hz) hx hy
  rwa [sub_self, norm_zero, zero_add, mul_assoc, ← pow_two] at h

/-- **First-order Taylor formula with a bound on the second derivative.** Let `f` be `C²` on an
open convex set `s`, with second derivative bounded by `C` on `s`. Then
`‖f y - f x - Df(x) (y - x)‖ ≤ (C / 2) ‖y - x‖ ^ 2` for `x, y ∈ s`. -/
theorem _root_.ContDiffOn.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le
    (hf : ContDiffOn 𝕜 2 f s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (hC : ∀ z ∈ s, ‖iteratedFDeriv 𝕜 2 f z‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ C / 2 * ‖y - x‖ ^ 2 := by
  have hat (z : E) (hz : z ∈ s) : ContDiffAt 𝕜 2 f z := hf.contDiffAt (hs.mem_nhds hz)
  exact hconv.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le
    (fun z hz ↦ (hat z hz).differentiableAt two_ne_zero)
    (fun z hz ↦ ((hat z hz).hasFDerivAt_fderiv le_rfl).differentiableAt) hC hx hy

end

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

/-- Let `f` be a differentiable map between real normed spaces whose derivative `Df` is
`L`-Lipschitz. If `‖f‖ ≤ A` everywhere, then `‖Df‖ ≤ √(2 A L)` everywhere. Landau's inequality for
a bounded second derivative, `Differentiable.norm_fderiv_le_sqrt_two_mul`, follows. -/
theorem _root_.Differentiable.norm_fderiv_le_sqrt_two_mul_of_lipschitzWith (hf : Differentiable ℝ f)
    {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ f)) (x : E) :
    ‖fderiv ℝ f x‖ ≤ √(2 * A * L) := by
  -- Taylor's formula from `x` to `x + v` and to `x - v` bounds `2 Df(x) v`.
  have hT (v : E) : ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ L / 2 * ‖v‖ ^ 2 := by
    have := convex_univ.norm_image_sub_sub_le_of_lipschitzOnWith
      (fun z _ ↦ (hf z).hasFDerivAt.hasFDerivWithinAt) hL.lipschitzOnWith
      (Set.mem_univ x) (Set.mem_univ x) (Set.mem_univ (x + v))
    rw [sub_self, norm_zero, zero_add, add_sub_cancel_left] at this
    exact this.trans_eq (by ring)
  have h (v : E) : ‖fderiv ℝ f x v‖ ≤ A + (L : ℝ) / 2 * ‖v‖ ^ 2 := by
    have h₁ := hT v
    have h₂ := hT (-v)
    rw [norm_neg, map_neg] at h₂
    have e : (2 : ℝ) • fderiv ℝ f x v = (f (x + v) - f (x + -v)) -
        ((f (x + v) - f x - fderiv ℝ f x v) - (f (x + -v) - f x - -fderiv ℝ f x v)) := by
      module
    have h₃ := norm_sub_le_of_le (norm_sub_le_of_le (hA (x + v)) (hA (x + -v)))
      (norm_sub_le_of_le h₁ h₂)
    rw [← e, norm_smul, Real.norm_two] at h₃
    linarith
  -- Apply this to `r v` and optimise over `r > 0`.
  refine (fderiv ℝ f x).opNorm_le_sqrt_of_forall_sq_norm_le fun v ↦ ?_
  refine (Real.sq_le_four_mul_mul_of_forall_le (a := A) (b := (L : ℝ) / 2 * ‖v‖ ^ 2) (norm_nonneg _)
    fun r hr ↦ ?_).trans_eq (by ring)
  have hr' := h (r • v)
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le] at hr'
  field_simp
  linarith

/-- **Landau's inequality** on the whole space. Let `f` be a differentiable map between real normed
spaces whose derivative `Df` is differentiable. If `‖f‖ ≤ A` and `‖D²f‖ ≤ B` everywhere, then
`‖Df‖ ≤ √(2 A B)` everywhere.

For functions on `ℝ` this is in Landau 1914, pp. 45–46, and the constant `√2` is the best one by
pp. 46–47 there. That it is the best one is a statement of the literature, not proved here. -/
theorem _root_.Differentiable.norm_fderiv_le_sqrt_two_mul (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {A B : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B) (x : E) : ‖fderiv ℝ f x‖ ≤ √(2 * A * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  simpa [hB0] using hf.norm_fderiv_le_sqrt_two_mul_of_lipschitzWith hA
    (lipschitzWith_fderiv_of_norm_iteratedFDeriv_le hf' hB) x

end TauCeti
