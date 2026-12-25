/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superlinear convergence of Newton's method without a Lipschitz condition

Let `E` be a Banach space and `f : E → F` have derivative `f' x` at every point near a zero `x⋆`,
with `f'` continuous at `x⋆` and `f'(x⋆)` invertible. No Lipschitz or Hölder condition is imposed
on `f'`. Then the Newton map is superlinear at `x⋆`,
`newtonMap f x - x⋆ = o(x - x⋆)` as `x → x⋆`, and consequently there is a ball about `x⋆` from
which the Newton iterates never leave, converge to `x⋆`, and converge superlinearly:
`x_{k+1} - x⋆ = o(x_k - x⋆)`.

Without a Lipschitz condition on `f'` the convergence need not be quadratic; under the
affine-covariant Lipschitz condition the quadratic rate is proved in
`TauCeti.Analysis.NonlinearEquations.AffineCovariant`.

Writing `r(x) = f'(x)(x - x⋆) - f(x)`, a Newton step at a point where `f'(x)` is invertible is
`newtonMap f x - x⋆ = f'(x)⁻¹ r(x)`. Since `f(x⋆) = 0`,
`r(x) = (f'(x) - f'(x⋆))(x - x⋆) - (f(x) - f(x⋆) - f'(x⋆)(x - x⋆))`, which is `o(x - x⋆)` by
continuity of `f'` at `x⋆` and differentiability of `f` at `x⋆`. Completeness of `E` makes the
invertible maps an open set on which inversion is continuous, so `f'(x)⁻¹` exists and is bounded
near `x⋆`.

## Main results

* `TauCeti.newtonMap_sub_isLittleO`: `newtonMap f x - x⋆ = o(x - x⋆)` as `x → x⋆`.
* `TauCeti.newtonSeq_superlinear`: local convergence of the Newton sequence to `x⋆` from a ball
  that it never leaves, with superlinear rate.
* `TauCeti.newtonSeq_dennisMore`: Newton iterates converging to `x⋆` satisfy the Dennis–Moré
  condition.

## References

* J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 11.2 and
  (11.8), p. 276.
* J. E. Dennis, Jr., J. J. Moré, *A characterization of superlinear convergence and its
  application to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560.
-/

public section

open Asymptotics Filter Metric
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Newton map is superlinear at a nondegenerate zero.** Let `E` be complete, let `f` have
derivative `f' x` at every point `x` near `x⋆`, let `f'` be continuous at `x⋆` with `f'(x⋆)`
invertible, and let `f(x⋆) = 0`. Then `newtonMap f x - x⋆ = o(x - x⋆)` as `x → x⋆`. -/
theorem newtonMap_sub_isLittleO {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hinv : (f' xStar).IsInvertible) (hzero : f xStar = 0) :
    (fun x ↦ newtonMap f x - xStar) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
  -- The residual `r x = f'(x)(x - x⋆) - f(x)` of the linearization at `x` is `o(x - x⋆)`.
  set r : E → F := fun x ↦ f' x (x - xStar) - f x
  have hlin : (fun x ↦ (f' x - f' xStar) (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hf' c hc] with x hx
    rw [dist_eq_norm] at hx
    exact ((f' x - f' xStar).le_opNorm _).trans (by gcongr)
  have hr : r =o[𝓝 xStar] (fun x ↦ x - xStar) :=
    (hlin.sub hf.self_of_nhds.isLittleO).congr_left fun x ↦ by
      simp only [r, hzero, sub_apply, sub_zero]
      abel
  -- Near `x⋆` the derivative is invertible, with inverse bounded by `‖f'(x⋆)⁻¹‖ + 1`.
  have hcont : ContinuousAt (fun x ↦ (f' x).inverse) xStar :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hf'
  have hbdd : ∀ᶠ x in 𝓝 xStar, ‖(f' x).inverse‖ ≤ ‖(f' xStar).inverse‖ + 1 :=
    hcont.norm.eventually_le_const (lt_add_one _)
  have hO : (fun x ↦ newtonMap f x - xStar) =O[𝓝 xStar] r := by
    refine IsBigO.of_bound (‖(f' xStar).inverse‖ + 1) ?_
    filter_upwards [hf, hf'.eventually hinv.eventually_nhds, hbdd] with x hx hxinv hxb
    have hstep : newtonMap f x - xStar = (f' x).inverse (r x) := by
      rw [newtonMap_def, hx.fderiv, map_sub, hxinv.inverse_apply_self]
      abel
    rw [hstep]
    exact ((f' x).inverse.le_opNorm _).trans (by gcongr)
  exact hO.trans_isLittleO hr

/-- **Local superlinear convergence of Newton's method.** Under the hypotheses of
`TauCeti.newtonMap_sub_isLittleO` there is `δ > 0` such that from every `x₀ ∈ B(x⋆, δ)` the
Newton sequence stays in `B(x⋆, δ)`, converges to `x⋆`, and converges superlinearly:
`x_{k+1} - x⋆ = o(x_k - x⋆)` as `k → ∞`. -/
theorem newtonSeq_superlinear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hinv : (f' xStar).IsInvertible) (hzero : f xStar = 0) :
    ∃ δ > 0, ∀ x₀ ∈ ball xStar δ, (∀ k, newtonSeq f x₀ k ∈ ball xStar δ) ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (fun k ↦ newtonSeq f x₀ (k + 1) - xStar) =o[atTop] (fun k ↦ newtonSeq f x₀ k - xStar) := by
  have ho := newtonMap_sub_isLittleO hf hf' hinv hzero
  -- On a small ball each Newton step at least halves the error.
  obtain ⟨δ, hδ, hhalf⟩ := Metric.eventually_nhds_iff_ball.1 (ho.def (one_half_pos (α := ℝ)))
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hseq (k : ℕ) : newtonSeq f x₀ k ∈ ball xStar δ ∧
      ‖newtonSeq f x₀ k - xStar‖ ≤ (1 / 2) ^ k * ‖x₀ - xStar‖ := by
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      have h := hhalf _ ih.1
      rw [newtonSeq_succ]
      refine ⟨mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 ih.1)), ?_⟩
      · linarith [norm_nonneg (newtonSeq f x₀ k - xStar)]
      · rw [pow_succ]
        linarith [ih.2]
  have htend : Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hseq k).2) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖x₀ - xStar‖
  refine ⟨fun k ↦ (hseq k).1, htend, ?_⟩
  simpa only [Function.comp_def, newtonSeq_succ] using ho.comp_tendsto htend

/-- **Newton's sequence satisfies the Dennis–Moré condition.** Let `E` be complete, let `f` have
derivative `f' x` at every `x` near `x⋆`, with `f'` continuous at `x⋆` and `f' x⋆` invertible, and
let the Newton iterates from `x₀` converge to `x⋆`. Then they are eventually of the form
`x_{k+1} = x_k - B_k⁻¹ f (x_k)` with `B_k = f' (x_k)` invertible, and they satisfy
`‖(B_k - f' x⋆) s_k‖ / ‖s_k‖ → 0`: this quotient is at most `‖f' (x_k) - f' x⋆‖`, which tends to
`0` by continuity of `f'`. When `f x⋆ = 0`, `TauCeti.newtonSeq_superlinear` gives a ball of
starting points from which the Newton iterates converge to `x⋆`, superlinearly. -/
theorem newtonSeq_dennisMore {f : E → F} {f' : E → E →L[ℝ] F} {xStar x₀ : E}
    (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hinv : (f' xStar).IsInvertible) (hx : Tendsto (newtonSeq f x₀) atTop (𝓝 xStar)) :
    (∀ᶠ k in atTop, (f' (newtonSeq f x₀ k)).IsInvertible ∧
      newtonSeq f x₀ (k + 1) =
        newtonSeq f x₀ k - (f' (newtonSeq f x₀ k)).inverse (f (newtonSeq f x₀ k))) ∧
    Tendsto (fun k ↦ ‖(f' (newtonSeq f x₀ k) - f' xStar)
        (newtonSeq f x₀ (k + 1) - newtonSeq f x₀ k)‖ /
      ‖newtonSeq f x₀ (k + 1) - newtonSeq f x₀ k‖) atTop (𝓝 0) := by
  have hB : Tendsto (fun k ↦ ‖f' (newtonSeq f x₀ k) - f' xStar‖) atTop (𝓝 0) := by
    simpa using ((hf'.tendsto.comp hx).sub_const (f' xStar)).norm
  refine ⟨?_, squeeze_zero (fun _ ↦ by positivity)
    (fun _ ↦ ContinuousLinearMap.ratio_le_opNorm _ _) hB⟩
  filter_upwards [hx.eventually (hf.and (hf'.eventually hinv.eventually_nhds))] with k ⟨hd, hk⟩
  exact ⟨hk, by rw [newtonSeq_succ, newtonMap_def, hd.fderiv]⟩

end TauCeti
