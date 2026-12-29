/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.GradientFlow
public import TauCeti.Analysis.Calculus.Morse.Linearization
-- Private: Grönwall's inequality, the uniform convergence rate near a compact critical set,
-- eventual differentiability of `C^n` functions and the rate of descent along `-∇ f` are used only
-- inside proofs; no declaration below exposes their APIs.
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Convergence
import TauCeti.Analysis.Calculus.Morse.Lojasiewicz.UniformDecay
import TauCeti.Analysis.ODE.Gronwall

/-!
# Exponential convergence of a negative gradient trajectory

Let `γ` solve the negative gradient equation on a real Hilbert space for `t > a`, and suppose
`γ t` tends to `p` at infinity. Suppose `f` is differentiable near `p` and satisfies the one-sided
**Łojasiewicz gradient inequality** with exponent `1/2`,

`lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2` for `x` near `p`, with `lam > 0`.

Then `‖γ t - p‖ ≤ C * exp (-μ * t)` for some `μ, C > 0` and all sufficiently large `t`.
The energy `f (γ t) - f p` decays exponentially too. When `f` is `C²` at `p`, the gradient
vanishes there and both gradient and velocity decay exponentially. If `f` is `C³` at `p`, the
same holds for the difference of Hessians `Hess f (γ t) - Hess f (p)`. For backward trajectories
on `t < a`, use the reversed difference `f p - f x` in the gradient inequality. No condition
is needed at the finite endpoint in either direction.

This is the asymptotic input the moduli spaces of Morse and
Floer theory are built on: it is what puts a trajectory running between two critical points into
the weighted Sobolev spaces on which the linearized operator `d/ds + A(s)` is Fredholm, and it is
what makes the ends of a trajectory converge fast enough for the broken-trajectory compactness and
gluing arguments that assemble the Morse and Floer complexes.

## The inequality

The stronger inequality with `|f x - f p|` holds near every nondegenerate critical point.
This is the **Morse form of Łojasiewicz's gradient inequality**
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq`). Both halves of
it come from the linearization `TauCeti.hessianOperator` of the gradient. Since the Hessian
operator is invertible, the gradient is bounded below by a multiple of the distance to `p`
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient`); since it vanishes at
`p` and is bounded above by a multiple of that distance, the mean value inequality bounds the
energy by the *square* of the distance (`ContDiffAt.exists_abs_sub_le_mul_norm_sub_sq`, which needs
no nondegeneracy). It also holds near every point of a Morse–Bott critical manifold, where the
critical points are not isolated; in product coordinates this is
`TauCeti.exists_mul_abs_sub_le_norm_fderiv_sq_of_ker_le`. Both two-sided estimates imply
the signed inequalities in either time direction.

## The argument

On a sufficiently late tail the energy `g t = f (γ t) - f p` is nonnegative since `f ∘ γ` is
antitone there and tends to `f p`. The energy satisfies `g' = -‖∇ f (γ t)‖ ^ 2 ≤ -lam * g`,
so `g` decays like `exp (-lam * t)`.

The quadratic form of an indefinite Hessian can vanish on nonzero vectors, so the energy
difference need not uniformly control the squared distance to `p`. The
distance is instead recovered from the *length* of the trajectory, which by the Łojasiewicz length
bound is at most a multiple of `sqrt (g t)`, and so decays like `exp (-lam * t / 2)`. This is the
explicit estimate `IsIntegralCurveOn.exists_tendsto_atTop_and_norm_sub_le_mul_exp`; the
convergence theorem below is the case `K = {p}` of its uniform form
`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`.

## Main results

* `IsIntegralCurveOn.exists_sub_le_mul_exp_atTop`: the energy along a trajectory
  converging to a point satisfying the forward inequality decays exponentially.
* `IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`: **the trajectory itself
  converges exponentially fast**.
* `IsIntegralCurveOn.exists_norm_gradient_le_mul_exp_atTop` and
  `IsIntegralCurveOn.exists_norm_deriv_le_mul_exp_atTop`: the gradient and velocity decay
  exponentially if `f` is `C²` at the limit.
* `IsIntegralCurveOn.exists_norm_hessianOperator_sub_le_mul_exp_atTop`: for `f` of class `C³` at
  the limit, the Hessian operator along the trajectory converges exponentially to its limit.
* The corresponding `atBot` theorems give backward-time energy, position, gradient, velocity and
  Hessian decay by reversing time and negating the function.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014, Chapter 2.
* M. Schwarz, *Morse Homology*, Birkhäuser, 1993, Chapter 2, where the exponential convergence of
  trajectories is what places them in the weighted Sobolev spaces of the Fredholm theory.
-/

public section

open Filter InnerProductSpace Set TauCeti
open scoped Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {p : E} {a : ℝ}

/-! ### Decay along a trajectory -/

namespace IsIntegralCurveOn

section Forward

variable (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi a))
include hγ

/-- **Energy decay in forward time.** Assume differentiability near the limit `p` and the
square-gradient inequality there for `f x - f p`. The energy excess decays exponentially. -/
theorem exists_sub_le_mul_exp_atTop
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, f (γ t) - f p ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨lam, hlam, hL⟩ := hloj
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hconv.eventually (hL.and hdiff)).and (eventually_gt_atTop a))
  refine ⟨lam, hlam, exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul
    (T := T) (lam := lam) (g' := fun s ↦ -‖∇ f (γ s)‖ ^ 2) ?_ ?_⟩
  · intro s hs
    obtain ⟨⟨-, hd⟩, has⟩ := hT s hs
    exact ((hγ.hasDerivWithinAt_comp_neg_gradient has hd).hasDerivAt
      (Ioi_mem_nhds has)).sub_const _
  · intro s hs
    rw [neg_mul]
    exact neg_le_neg (hT s hs).1.1

/-- **Exponential convergence in forward time.** Assume differentiability near the limit `p`
and the square-gradient inequality for `f x - f p`. Apply the uniform rate theorem to `{p}`. -/
theorem exists_norm_sub_le_mul_exp_atTop
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖γ t - p‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, h⟩ := isCompact_singleton.exists_pos_forall_norm_sub_le_mul_exp_atTop
    (b := f p) (fun _ hq ↦ by rw [hq]) (by rwa [nhdsSet_singleton]) fun _ hq ↦ by rwa [hq]
  exact ⟨μ, hμ, h hγ rfl hconv⟩

/-- **Exponential decay of the gradient in forward time.** If `f` is `C²` at the limit, the
gradient vanishes there by convergence. The local Lipschitz bound then gives exponential decay. -/
theorem exists_norm_gradient_le_mul_exp_atTop
    (hf : ContDiffAt ℝ 2 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖∇ f (γ t)‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := hγ.exists_norm_sub_le_mul_exp_atTop
    (hf.eventually_differentiableAt one_le_two) hloj hconv
  have hcrit : ∇ f p = 0 := by
    have hnear := (hf.eventually_differentiableAt one_le_two).and
      (hf.continuousAt.eventually (Ioi_mem_nhds (sub_one_lt (f p))))
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((hconv.eventually hnear).and (eventually_gt_atTop a))
    have hγT : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici T) :=
      hγ.mono fun t ht ↦ (hT t ht).2
    exact hγT.gradient_eq_zero_of_tendsto
      (fun t ht ↦ (hT t ht).1.1) (fun t ht ↦ (mem_Ioi.mp (hT t ht).1.2).le) hconv
      (hf.gradient_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨D, hD, hgrad⟩ := hf.exists_norm_gradient_le_mul_norm_sub hcrit
  refine ⟨μ, hμ, D * C, mul_pos hD hC, ?_⟩
  filter_upwards [hpos, hconv.eventually hgrad] with t ht hgradt
  calc ‖∇ f (γ t)‖ ≤ D * ‖γ t - p‖ := hgradt
    _ ≤ D * (C * Real.exp (-(μ * t))) := mul_le_mul_of_nonneg_left ht hD.le
    _ = D * C * Real.exp (-(μ * t)) := by ring

/-- **The velocity of a trajectory decays exponentially when `f` is `C²` at the limit
and satisfies the forward inequality there.** -/
theorem exists_norm_deriv_le_mul_exp_atTop
    (hf : ContDiffAt ℝ 2 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖deriv γ t‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hbound⟩ :=
    hγ.exists_norm_gradient_le_mul_exp_atTop hf hloj hconv
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop a] with t ht hta
  have hderiv := (hγ t hta).hasDerivAt (Ioi_mem_nhds hta)
  rw [hderiv.deriv, norm_neg]
  exact ht

/-- **The Hessian along a trajectory converging to a point with a Łojasiewicz inequality
converges exponentially.** For `f` of class `C³` at `p`, the Hessian operator is Lipschitz near
`p`, so the exponential convergence of `γ t` to `p` carries over to `Hess f(γ t) → Hess f(p)`. -/
theorem exists_norm_hessianOperator_sub_le_mul_exp_atTop
    (hf : ContDiffAt ℝ 3 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      ‖hessianOperator f (γ t) - hessianOperator f p‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := hγ.exists_norm_sub_le_mul_exp_atTop
    (hf.eventually_differentiableAt (by norm_num)) hloj hconv
  obtain ⟨K, hK, hbound⟩ := hf.exists_norm_hessianOperator_sub_le_of_norm_sub_le hconv hpos
  refine ⟨μ, hμ, K * C, by positivity, ?_⟩
  simpa only [mul_assoc] using hbound

end Forward

section Backward

variable (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio a))
include hγ

/-- **Energy decay in backward time.** The square-gradient inequality near the limit `p`
is needed only for the difference `f p - f x`. -/
theorem exists_sub_le_mul_exp_atBot
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, f p - f (γ t) ≤ C * Real.exp (μ * t) := by
  have hrev : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) (Ioi (-a)) := by
    simpa using hγ.comp_neg_neg_gradient
  have hconv' : Tendsto (fun t ↦ γ (-t)) atTop (𝓝 p) := hconv.comp tendsto_neg_atTop_atBot
  obtain ⟨μ, hμ, C, hC, hbound⟩ := exists_sub_le_mul_exp_atTop hrev
    (hdiff.mono fun _ hx ↦ hx.neg) (exists_mul_sub_le_norm_gradient_sq_neg_iff.mpr hloj) hconv'
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with t ht
  simpa only [Pi.neg_apply, neg_sub_neg, neg_neg, mul_neg] using ht

/-- **Exponential convergence in backward time.** Assume differentiability near the limit `p`
and the square-gradient inequality for `f p - f x`. Apply the uniform rate theorem to `{p}`. -/
theorem exists_norm_sub_le_mul_exp_atBot
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖γ t - p‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, h⟩ := isCompact_singleton.exists_pos_forall_norm_sub_le_mul_exp_atBot
    (b := f p) (fun _ hq ↦ by rw [hq]) (by rwa [nhdsSet_singleton]) fun _ hq ↦ by rwa [hq]
  exact ⟨μ, hμ, h hγ rfl hconv⟩

/-- **Exponential decay of the gradient in backward time.** Reverse time and negate the
potential to apply forward decay when `f` is `C²` at the limit. -/
theorem exists_norm_gradient_le_mul_exp_atBot
    (hf : ContDiffAt ℝ 2 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖∇ f (γ t)‖ ≤ C * Real.exp (μ * t) := by
  have hrev : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) (Ioi (-a)) := by
    simpa using hγ.comp_neg_neg_gradient
  obtain ⟨μ, hμ, C, hC, hbound⟩ := hrev.exists_norm_gradient_le_mul_exp_atTop hf.neg
    (exists_mul_sub_le_norm_gradient_sq_neg_iff.mpr hloj) (hconv.comp tendsto_neg_atTop_atBot)
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with t ht
  simpa only [gradient_neg, norm_neg, neg_neg, mul_neg] using ht

/-- **The velocity of a backward trajectory decays exponentially when `f` is `C²` at
the limit and satisfies the backward inequality there.** -/
theorem exists_norm_deriv_le_mul_exp_atBot
    (hf : ContDiffAt ℝ 2 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖deriv γ t‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, C, hC, hbound⟩ :=
    hγ.exists_norm_gradient_le_mul_exp_atBot hf hloj hconv
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [hbound, eventually_lt_atBot a] with t ht hta
  have hderiv := (hγ t hta).hasDerivAt (Iio_mem_nhds hta)
  rw [hderiv.deriv, norm_neg]
  exact ht

/-- **The Hessian along a backward trajectory converging to a point with a Łojasiewicz
inequality converges exponentially if `f` is `C³` there.** -/
theorem exists_norm_hessianOperator_sub_le_mul_exp_atBot
    (hf : ContDiffAt ℝ 3 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot,
      ‖hessianOperator f (γ t) - hessianOperator f p‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := hγ.exists_norm_sub_le_mul_exp_atBot
    (hf.eventually_differentiableAt (by norm_num)) hloj hconv
  obtain ⟨K, hK, hbound⟩ := hf.exists_norm_hessianOperator_sub_le_of_norm_sub_le hconv hpos
  refine ⟨μ, hμ, K * C, by positivity, ?_⟩
  simpa only [mul_assoc] using hbound

end Backward

end IsIntegralCurveOn
