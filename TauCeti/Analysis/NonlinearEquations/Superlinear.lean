/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superlinear convergence of Newton's method

Let `f` be differentiable near a zero `x⋆`, with a derivative `f'` that is continuous at `x⋆` and
invertible there. No Lipschitz condition on `f'` is assumed. Then the Newton map
`N x = x - f'(x)⁻¹ (f x)` satisfies `N x - x⋆ = o(x - x⋆)` as `x → x⋆`, and so Newton's method
converges superlinearly from every starting point in a ball about `x⋆`. A Lipschitz condition on
the derivative improves the rate to quadratic; continuity alone does not, as the function
`x ↦ x + sign x * |x| ^ (3 / 2)` shows.

The proof writes `N x - x⋆ = -f'(x)⁻¹ (f x - f'(x) (x - x⋆))`. The residual is `o(x - x⋆)` by
differentiability of `f` at `x⋆` and continuity of `f'` there, and the inverses `f'(x)⁻¹` are
bounded near `x⋆` because inversion of continuous linear maps is continuous at an invertible map
of a Banach space. Only the domain needs to be complete.

The passage from the estimate for the map to the convergence of its iterates is a statement about
an arbitrary self-map `g` with `g x - x⋆ = o(x - x⋆)`.

## Main results

* `TauCeti.exists_forall_iterate_mem_ball_of_isLittleO`: if `g x - x⋆ = o(x - x⋆)` as `x → x⋆`,
  the iterates of `g` from every point of some ball about `x⋆` stay in the ball, converge to
  `x⋆`, and do so superlinearly.
* `TauCeti.newtonMap_sub_isLittleO_of_isInvertible`, `TauCeti.newtonMap_sub_isLittleO`: the Newton
  map is superlinear at a nondegenerate zero.
* `TauCeti.newtonSeq_superlinear_of_isInvertible`, `TauCeti.newtonSeq_superlinear`: local
  superlinear convergence of Newton's method.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 11.2
  and (11.8), p. 276.
-/

public section

open Filter Metric Asymptotics Topology

namespace TauCeti

section Iterate

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Local convergence of a superlinear iteration.** If `g x - x⋆ = o(x - x⋆)` as `x → x⋆`, then
there is a ball about `x⋆` that the iterates of `g` never leave, in which they converge to `x⋆`,
and the convergence is superlinear: `g^[k + 1] x₀ - x⋆ = o(g^[k] x₀ - x⋆)` as `k → ∞`. -/
theorem exists_forall_iterate_mem_ball_of_isLittleO {g : E → E} {xStar : E}
    (hg : (fun x ↦ g x - xStar) =o[𝓝 xStar] fun x ↦ x - xStar) :
    ∃ δ > 0, ∀ x₀ ∈ ball xStar δ, (∀ k, g^[k] x₀ ∈ ball xStar δ) ∧
      Tendsto (fun k ↦ g^[k] x₀) atTop (𝓝 xStar) ∧
      (fun k ↦ g^[k + 1] x₀ - xStar) =o[atTop] fun k ↦ g^[k] x₀ - xStar := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.def (half_pos one_pos))
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hmem (k : ℕ) : g^[k] x₀ ∈ ball xStar δ := by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', mem_ball_iff_norm]
      linarith [hball _ ih, mem_ball_iff_norm.1 ih, norm_nonneg (g^[k] x₀ - xStar)]
  have hbound (k : ℕ) : ‖g^[k] x₀ - xStar‖ ≤ (1 / 2) ^ k * ‖x₀ - xStar‖ := by
    induction k with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      linarith [hball _ (hmem k)]
  have htend : Tendsto (fun k ↦ g^[k] x₀) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const ‖x₀ - xStar‖
  refine ⟨hmem, htend, ?_⟩
  simpa only [Function.iterate_succ_apply', Function.comp_def] using hg.comp_tendsto htend

end Iterate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The Newton map is superlinear at a nondegenerate zero.** If `f` has derivative `f' x` at
every `x` near a zero `x⋆`, with `f'` continuous at `x⋆` and `f' x⋆` invertible, then
`newtonMap f x - x⋆ = o(x - x⋆)` as `x → x⋆`. No Lipschitz condition on `f'` is needed, and only
the domain has to be complete. -/
theorem newtonMap_sub_isLittleO_of_isInvertible [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {xStar : E} (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    (fun x ↦ newtonMap f x - xStar) =o[𝓝 xStar] fun x ↦ x - xStar := by
  -- The inverses `f'(x)⁻¹` exist and are bounded near `x⋆`.
  have hev : ∀ᶠ x in 𝓝 xStar, (f' x).IsInvertible := hf'.eventually hinv.eventually_nhds
  have hcont : ContinuousAt (fun x ↦ (f' x).inverse) xStar :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hf'
  obtain ⟨C, hC, hbdd⟩ := (hcont.norm.isBigO_one ℝ).exists_pos
  -- The residual `f x - f'(x) (x - x⋆)` is `o(x - x⋆)`.
  have h₁ : (fun x ↦ f x - f xStar - f' xStar (x - xStar)) =o[𝓝 xStar] fun x ↦ x - xStar :=
    hf.self_of_nhds.isLittleO
  have h₂ : (fun x ↦ (f' x - f' xStar) (x - xStar)) =o[𝓝 xStar] fun x ↦ x - xStar := by
    have h : (fun x ↦ f' x - f' xStar) =o[𝓝 xStar] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hf')
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [h.def hc] with x hx
    rw [norm_one, mul_one] at hx
    exact ((f' x - f' xStar).le_opNorm _).trans (by gcongr)
  have hres : (fun x ↦ f x - f' x (x - xStar)) =o[𝓝 xStar] fun x ↦ x - xStar := by
    refine (h₁.sub h₂).congr_left fun x ↦ ?_
    rw [hzero, sub_zero, sub_apply]
    abel
  refine isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [hf, hev, hbdd.bound, hres.def (div_pos hc hC)] with x hx hxinv hxC hxres
  rw [Real.norm_eq_abs, abs_norm, norm_one, mul_one] at hxC
  have hN : newtonMap f x - xStar = -(f' x).inverse (f x - f' x (x - xStar)) := by
    rw [newtonMap_def, hx.fderiv, map_sub, hxinv.inverse_apply_self]
    abel
  rw [hN, norm_neg]
  calc ‖(f' x).inverse (f x - f' x (x - xStar))‖
    _ ≤ ‖(f' x).inverse‖ * ‖f x - f' x (x - xStar)‖ := (f' x).inverse.le_opNorm _
    _ ≤ C * (c / C * ‖x - xStar‖) := by gcongr
    _ = c * ‖x - xStar‖ := by field_simp

/-- **Local superlinear convergence of Newton's method.** If `f` has derivative `f' x` at every
`x` near a zero `x⋆`, with `f'` continuous at `x⋆` and `f' x⋆` invertible, there is a ball about
`x⋆` that the Newton sequence from any of its points never leaves, in which it converges to `x⋆`,
with `x_{k+1} - x⋆ = o(x_k - x⋆)`. -/
theorem newtonSeq_superlinear_of_isInvertible [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {xStar : E} (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ δ > 0, ∀ x₀ ∈ ball xStar δ, (∀ k, newtonSeq f x₀ k ∈ ball xStar δ) ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (fun k ↦ newtonSeq f x₀ (k + 1) - xStar) =o[atTop] fun k ↦ newtonSeq f x₀ k - xStar := by
  simpa only [← newtonSeq_def] using exists_forall_iterate_mem_ball_of_isLittleO
    (newtonMap_sub_isLittleO_of_isInvertible hf hf' hzero hinv)

/-- **The Newton map is superlinear at a nondegenerate zero**, for a function differentiable on a
ball about the zero `x⋆` whose derivative is continuous at `x⋆` and is a continuous linear
equivalence there: `newtonMap f x - x⋆ = o(x - x⋆)` as `x → x⋆`. -/
theorem newtonMap_sub_isLittleO [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ} (A : E ≃L[ℝ] F) (hκ : 0 < κ)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    (fun x ↦ newtonMap f x - xStar) =o[𝓝 xStar] (fun x ↦ x - xStar) :=
  newtonMap_sub_isLittleO_of_isInvertible (eventually_of_mem (ball_mem_nhds _ hκ) hf) hf' hzero
    (hA ▸ ContinuousLinearMap.isInvertible_equiv)

/-- **Local superlinear convergence of Newton's method**, for a function differentiable on a ball
about the zero `x⋆` whose derivative is continuous at `x⋆` and is a continuous linear equivalence
there: there is a ball about `x⋆` that the Newton sequence never leaves, in which it converges to
`x⋆` superlinearly. -/
theorem newtonSeq_superlinear [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ} (A : E ≃L[ℝ] F) (hκ : 0 < κ)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hzero : f xStar = 0) (hA : f' xStar = (A : E →L[ℝ] F)) :
    ∃ δ > 0, ∀ x₀ ∈ ball xStar δ, (∀ k, newtonSeq f x₀ k ∈ ball xStar δ) ∧
      Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) ∧
      (fun k ↦ newtonSeq f x₀ (k + 1) - xStar) =o[atTop] (fun k ↦ newtonSeq f x₀ k - xStar) :=
  newtonSeq_superlinear_of_isInvertible (eventually_of_mem (ball_mem_nhds _ hκ) hf) hf' hzero
    (hA ▸ ContinuousLinearMap.isInvertible_equiv)

end TauCeti
