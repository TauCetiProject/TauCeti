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
import TauCeti.Analysis.Calculus.Morse.Lojasiewicz.UniformDecay
import TauCeti.Analysis.ODE.Gronwall

/-!
# Exponential convergence of a negative gradient trajectory

A negative gradient trajectory that converges to a critical point `p` near which `f` satisfies
**Łojasiewicz's gradient inequality** with the optimal exponent `1/2`,

`lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2` for `x` near `p`, with `lam > 0`,

converges to it at an exponential rate:

`‖γ t - p‖ ≤ C * exp (-μ * t)` for large `t`,

and the same holds for the energy `f (γ t) - f p`, and, when `f` is `C³` at `p`, for the Hessian
operator `Hess f (γ t) - Hess f (p)`. This is the asymptotic input the moduli spaces of Morse and
Floer theory are built on: it is what puts a trajectory running between two critical points into
the weighted Sobolev spaces on which the linearized operator `d/ds + A(s)` is Fredholm, and it is
what makes the ends of a trajectory converge fast enough for the broken-trajectory compactness and
gluing arguments that assemble the Morse and Floer complexes.

## The inequality

The inequality holds near every nondegenerate critical point: this is the **Morse form of
Łojasiewicz's gradient inequality**
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq`). Both halves of
it come from the linearization `TauCeti.hessianOperator` of the gradient. Since the Hessian
operator is invertible, the gradient is bounded below by a multiple of the distance to `p`
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient`); since it vanishes at
`p` and is bounded above by a multiple of that distance, the mean value inequality bounds the
energy by the *square* of the distance (`ContDiffAt.exists_abs_sub_le_mul_norm_sub_sq`, which needs
no nondegeneracy). It also holds near every point of a Morse–Bott critical manifold, where the
critical points are not isolated; in product coordinates this is
`TauCeti.exists_mul_abs_sub_le_norm_fderiv_sq_of_ker_le`. The theorems below take the inequality as
a hypothesis, so that they apply to both.

## The argument

Along the trajectory the energy `g t = f (γ t) - f p` is nonnegative — `f ∘ γ` is antitone and
tends to `f p` — and satisfies `g' = -‖∇ f (γ t)‖ ^ 2 ≤ -lam * g`, so `g` decays like
`exp (-lam * t)`.

That decay does not by itself bound `‖γ t - p‖`: an indefinite quadratic approximation has null
directions, so the energy difference does not uniformly control the squared distance to `p`. The
distance is instead recovered from the *length* of the trajectory, which by the Łojasiewicz length
bound is at most a multiple of `sqrt (g t)`, and so decays like `exp (-lam * t / 2)`. This is the
explicit estimate `IsIntegralCurveOn.exists_tendsto_atTop_and_norm_sub_le_mul_exp`; the
convergence theorem below is the case `K = {p}` of its uniform form
`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`.

## Main results

* `IsIntegralCurveOn.exists_sub_le_mul_exp_atTop`: the energy along a trajectory
  converging to a critical point with a Łojasiewicz inequality decays exponentially.
* `IsIntegralCurveOn.exists_norm_sub_le_mul_exp_atTop`: **the trajectory itself
  converges exponentially fast**.
* `IsIntegralCurveOn.exists_norm_gradient_le_mul_exp_atTop` and
  `IsIntegralCurveOn.exists_norm_deriv_le_mul_exp_atTop`: the gradient and velocity decay
  exponentially.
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

variable {T lam : ℝ}

/-- Along a negative gradient trajectory the energy `f (γ t) - f p` has derivative
`-‖∇ f (γ t)‖ ^ 2`. -/
private theorem hasDerivAt_energy {t : ℝ} (hderiv : HasDerivAt γ (-∇ f (γ t)) t)
    (hdiff : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun s ↦ f (γ s) - f p) (-‖∇ f (γ t)‖ ^ 2) t := by
  refine ((hdiff.hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv ?_).sub_const _
  rw [TauCeti.fderiv_apply_neg_gradient]

/-- The data extracted from the hypotheses of the energy-decay theorem: a time `T` after which the
trajectory is confined to a neighbourhood of `p` on which Łojasiewicz's inequality holds and `f`
is differentiable. -/
private theorem exists_time_of_tendsto
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a))
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ lam > 0, ∃ T,
      (∀ t ∈ Ici T, HasDerivAt γ (-∇ f (γ t)) t) ∧
      (∀ t ∈ Ici T, DifferentiableAt ℝ f (γ t)) ∧
      (∀ t ∈ Ici T, lam * (f (γ t) - f p) ≤ ‖∇ f (γ t)‖ ^ 2) := by
  obtain ⟨lam, hlam, hloj⟩ := hloj
  have hloj' : ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2 := by
    filter_upwards [hloj] with x hx
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le).trans hx
  have hev : ∀ᶠ t in atTop,
      (lam * (f (γ t) - f p) ≤ ‖∇ f (γ t)‖ ^ 2 ∧ DifferentiableAt ℝ f (γ t)) ∧ a < t :=
    (hconv.eventually (hloj'.and hdiff)).and (eventually_gt_atTop a)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hderiv : ∀ t ∈ Ici T, HasDerivAt γ (-∇ f (γ t)) t := fun t ht ↦
    (hγ t (hT t ht).2.le).hasDerivAt (Ici_mem_nhds (hT t ht).2)
  exact ⟨lam, hlam, T, hderiv, fun t ht ↦ (hT t ht).1.2, fun t ht ↦ (hT t ht).1.1⟩

/-- **The energy along a trajectory converging to a critical point with a Łojasiewicz inequality
decays exponentially.** -/
theorem exists_sub_le_mul_exp_atTop (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a))
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, f (γ t) - f p ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨lam, hlam, T, hderiv, hdiff, hloj⟩ := exists_time_of_tendsto hγ hdiff hloj hconv
  exact ⟨lam, hlam, exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul (lam := lam)
    (fun s hs ↦ hasDerivAt_energy (hderiv s hs) (hdiff s hs)) fun s hs ↦ by linarith [hloj s hs]⟩

/-- **A negative gradient trajectory converging to a critical point with a Łojasiewicz inequality
converges to it exponentially fast.** This is the case `K = {p}` of
`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`; the rate is half a Łojasiewicz constant
valid near `p`. -/
theorem exists_norm_sub_le_mul_exp_atTop (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a))
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖γ t - p‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, h⟩ := isCompact_singleton.exists_pos_forall_norm_sub_le_mul_exp_atTop
    (b := f p) (fun _ hq ↦ by rw [hq]) (by rwa [nhdsSet_singleton]) fun _ hq ↦ by rwa [hq]
  exact ⟨μ, hμ, h hγ rfl hconv⟩

/-- **The gradient along a trajectory converging to a critical point with a Łojasiewicz
inequality decays exponentially.** -/
theorem exists_norm_gradient_le_mul_exp_atTop
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a)) (hf : ContDiffAt ℝ 2 f p)
    (hcrit : ∇ f p = 0) (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖∇ f (γ t)‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := exists_norm_sub_le_mul_exp_atTop hγ
    (hf.eventually_differentiableAt one_le_two) hloj hconv
  obtain ⟨D, hD, hgrad⟩ := hf.exists_norm_gradient_le_mul_norm_sub hcrit
  refine ⟨μ, hμ, D * C, mul_pos hD hC, ?_⟩
  filter_upwards [hpos, hconv.eventually hgrad] with t ht hgradt
  calc ‖∇ f (γ t)‖ ≤ D * ‖γ t - p‖ := hgradt
    _ ≤ D * (C * Real.exp (-(μ * t))) := mul_le_mul_of_nonneg_left ht hD.le
    _ = D * C * Real.exp (-(μ * t)) := by ring

/-- **The velocity of a trajectory converging to a critical point with a Łojasiewicz inequality
decays exponentially.** -/
theorem exists_norm_deriv_le_mul_exp_atTop
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a)) (hf : ContDiffAt ℝ 2 f p)
    (hcrit : ∇ f p = 0) (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop, ‖deriv γ t‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hbound⟩ :=
    exists_norm_gradient_le_mul_exp_atTop hγ hf hcrit hloj hconv
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop a] with t ht hta
  have hderiv := (hγ t hta.le).hasDerivAt (Ici_mem_nhds hta)
  rw [hderiv.deriv, norm_neg]
  exact ht

/-- **The energy along a backward trajectory converging to a critical point with a Łojasiewicz
inequality decays exponentially.** -/
theorem exists_sub_le_mul_exp_atBot (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a))
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, f p - f (γ t) ≤ C * Real.exp (μ * t) := by
  have hrev : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) (Ici (-a)) := by
    simpa using hγ.comp_neg_neg_gradient
  have hconv' : Tendsto (fun t ↦ γ (-t)) atTop (𝓝 p) := hconv.comp tendsto_neg_atTop_atBot
  obtain ⟨μ, hμ, C, hC, hbound⟩ := exists_sub_le_mul_exp_atTop hrev
    (hdiff.mono fun _ hx ↦ hx.neg) (exists_mul_abs_sub_le_norm_gradient_sq_neg hloj) hconv'
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with t ht
  simpa [sub_eq_add_neg, add_comm] using ht

/-- **The backward-time form.** A negative gradient trajectory converging as `t → -∞` to a
critical point with a Łojasiewicz inequality converges to it exponentially fast. Reversing time
turns the trajectory into a negative gradient trajectory of `-f`, which satisfies the same
inequality at `p`. -/
theorem exists_norm_sub_le_mul_exp_atBot (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a))
    (hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖γ t - p‖ ≤ C * Real.exp (μ * t) := by
  have hrev : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ x ↦ -∇ (-f) x) (Ici (-a)) := by
    simpa using hγ.comp_neg_neg_gradient
  have hconv' : Tendsto (fun t ↦ γ (-t)) atTop (𝓝 p) := hconv.comp tendsto_neg_atTop_atBot
  obtain ⟨μ, hμ, C, hC, hbound⟩ := exists_norm_sub_le_mul_exp_atTop hrev
    (hdiff.mono fun _ hx ↦ hx.neg) (exists_mul_abs_sub_le_norm_gradient_sq_neg hloj) hconv'
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with t ht
  simpa using ht

/-- **The gradient along a backward trajectory converging to a critical point with a Łojasiewicz
inequality decays exponentially.** -/
theorem exists_norm_gradient_le_mul_exp_atBot
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a)) (hf : ContDiffAt ℝ 2 f p)
    (hcrit : ∇ f p = 0) (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖∇ f (γ t)‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := exists_norm_sub_le_mul_exp_atBot hγ
    (hf.eventually_differentiableAt one_le_two) hloj hconv
  obtain ⟨D, hD, hgrad⟩ := hf.exists_norm_gradient_le_mul_norm_sub hcrit
  refine ⟨μ, hμ, D * C, mul_pos hD hC, ?_⟩
  filter_upwards [hpos, hconv.eventually hgrad] with t ht hgradt
  calc ‖∇ f (γ t)‖ ≤ D * ‖γ t - p‖ := hgradt
    _ ≤ D * (C * Real.exp (μ * t)) := mul_le_mul_of_nonneg_left ht hD.le
    _ = D * C * Real.exp (μ * t) := by ring

/-- **The velocity of a backward trajectory converging to a critical point with a Łojasiewicz
inequality decays exponentially.** -/
theorem exists_norm_deriv_le_mul_exp_atBot
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a)) (hf : ContDiffAt ℝ 2 f p)
    (hcrit : ∇ f p = 0) (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot, ‖deriv γ t‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, C, hC, hbound⟩ :=
    exists_norm_gradient_le_mul_exp_atBot hγ hf hcrit hloj hconv
  refine ⟨μ, hμ, C, hC, ?_⟩
  filter_upwards [hbound, eventually_lt_atBot a] with t ht hta
  have hderiv := (hγ t hta.le).hasDerivAt (Iic_mem_nhds hta)
  rw [hderiv.deriv, norm_neg]
  exact ht

/-- **The Hessian along a trajectory converging to a critical point with a Łojasiewicz inequality
converges exponentially.** For `f` of class `C³` at `p`, the Hessian operator is Lipschitz near
`p`, so the exponential convergence of `γ t` to `p` carries over to `Hess f(γ t) → Hess f(p)`. -/
theorem exists_norm_hessianOperator_sub_le_mul_exp_atTop
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici a)) (hf : ContDiffAt ℝ 3 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
      ‖hessianOperator f (γ t) - hessianOperator f p‖ ≤ C * Real.exp (-(μ * t)) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := exists_norm_sub_le_mul_exp_atTop hγ
    (hf.eventually_differentiableAt (by norm_num)) hloj hconv
  obtain ⟨K, hK, hbound⟩ := hf.exists_norm_hessianOperator_sub_le_of_norm_sub_le hconv hpos
  refine ⟨μ, hμ, K * C, by positivity, ?_⟩
  simpa only [mul_assoc] using hbound

/-- **The Hessian along a backward trajectory converging to a critical point with a Łojasiewicz
inequality converges exponentially.** -/
theorem exists_norm_hessianOperator_sub_le_mul_exp_atBot
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iic a)) (hf : ContDiffAt ℝ 3 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2)
    (hconv : Tendsto γ atBot (𝓝 p)) :
    ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot,
      ‖hessianOperator f (γ t) - hessianOperator f p‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨μ, hμ, C, hC, hpos⟩ := exists_norm_sub_le_mul_exp_atBot hγ
    (hf.eventually_differentiableAt (by norm_num)) hloj hconv
  obtain ⟨K, hK, hbound⟩ := hf.exists_norm_hessianOperator_sub_le_of_norm_sub_le hconv hpos
  refine ⟨μ, hμ, K * C, by positivity, ?_⟩
  simpa only [mul_assoc] using hbound

end IsIntegralCurveOn
