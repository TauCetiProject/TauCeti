/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Sobolev.GraphStep.ZeroAtInfty
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Calculus.Morse.Energy
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The Sobolev moduli of connecting trajectories and the stable–unstable intersection

Let `f` be a function on a real Hilbert space `E` and `γ` a negative gradient trajectory,
`γ' = -∇f(γ)`, from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical point
`q` at `+∞`. Morse homology describes the trajectories from `p` to `q` in two ways.

* In the finite-dimensional flow model they are the points of `W^u(p) ∩ W^s(q)`, the points whose
  orbit under the negative gradient flow tends to `p` in backward and to `q` in forward time.
* In Schwarz's functional-analytic model they are the paths `ξ ∈ W^{1,2}(ℝ, E)` for which
  `γ + ξ` is again a negative gradient trajectory, the zeros of the trajectory section
  `TauCeti.WeakDerivStep.boundedTrajectorySection` of `-∇f` around `γ`, whose linearization is the
  Fredholm operator `ξ ↦ ξ' + Hess f(γ) ξ`. Here `ξ` is read through its continuous
  representative `TauCeti.WeakDerivStep.toZeroAtInfty`.

This file identifies the two sets, through the evaluation `ξ ↦ γ 0 + ξ 0` of the trajectory
`γ + ξ` at time `0`.

**Connecting trajectories differ by a `W^{1,2}` path.** If `δ` is another negative gradient
trajectory from `p` to `q`, then `δ - γ` is the continuous representative of a unique element of
`W^{1,2}(ℝ, E)` (`IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`). Near the nondegenerate
critical point `q` the distance to `q` is bounded by a multiple of the norm of the gradient
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_norm_sub_le_norm_gradient`), so for large times
`‖δ t - γ t‖²` is bounded by a multiple of `‖∇f(δ t)‖² + ‖∇f(γ t)‖²`, and similarly near `p`.
These energy densities are integrable, since the energy `f p - f q` of a trajectory is finite, so
`δ - γ` lies in `L²` (`IsIntegralCurve.memLp_two_sub`). For the same reason its derivative
`∇f(γ) - ∇f(δ)` lies in `L²` (`IsIntegralCurve.memLp_two_gradient`). No Lipschitz bound on the
gradient is used.

**Evaluation is a bijection.** When the gradient is globally Lipschitz, so that the negative
gradient flow `φ` exists, the evaluation at time `0` maps the set of `ξ ∈ W^{1,2}(ℝ, E)` for which
`γ + ξ` is a negative gradient trajectory bijectively onto `W^u(p) ∩ W^s(q)`
(`IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`). It lands there because `ξ` vanishes at `±∞`, and
it is injective because a trajectory is the orbit of its value at time `0`
(`IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`, which also describes the inverse);
the orbit of a point of `W^u(p) ∩ W^s(q)` is a trajectory from `p` to `q`, so by the first part it
is `γ + ξ` for some `ξ ∈ W^{1,2}(ℝ, E)`. The evaluation is the restriction of a continuous map on
`W^{1,2}(ℝ, E)`, since the continuous representative is bounded by the Sobolev norm.

## Main results

* `IsIntegralCurve.memLp_two_gradient`: the gradient along a trajectory of finite energy is square
  integrable.
* `IsIntegralCurve.memLp_two_sub`: two negative gradient trajectories from `p` to `q` differ by a
  square integrable path.
* `IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`: they differ by a unique element of
  `W^{1,2}(ℝ, E)`.
* `IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`: if `γ + ξ` is a negative gradient
  trajectory, then `ξ` is the orbit of `γ 0 + ξ 0` minus `γ`.
* `IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`: the evaluation at time `0` is a bijection from
  the Sobolev moduli onto `W^u(p) ∩ W^s(q)`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the trajectories between two critical points as the zero set of a section over a Sobolev
  space of paths).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 10 (the space of paths `γ + W^{1,2}(ℝ, E)` and its trajectories).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ δ : ℝ → E} {p q : E}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- **The gradient along a trajectory of finite energy is square integrable.** For a negative
gradient trajectory with finite limiting values of `f` at both ends, `t ↦ ∇f(γ t)`, which is minus
its velocity, lies in `L²(ℝ, E)`; this is the finite energy
`IsIntegralCurve.integrable_norm_gradient_sq`. -/
theorem memLp_two_gradient {cMinus cPlus : ℝ}
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hminus : Tendsto (f ∘ γ) atBot (𝓝 cMinus))
    (hplus : Tendsto (f ∘ γ) atTop (𝓝 cPlus)) :
    MemLp (fun t ↦ ∇ f (γ t)) 2 := by
  -- The gradient along `γ` is minus its derivative, hence measurable.
  have hmeas : AEStronglyMeasurable (fun t ↦ ∇ f (γ t)) volume := by
    convert (aestronglyMeasurable_deriv γ volume).neg using 1
    funext t
    simp [(hγ t).deriv]
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 (hγ.integrable_norm_gradient_sq hf hminus hplus)

/-- Along two curves tending to a nondegenerate critical point, their distance is eventually
bounded by a multiple of the sum of the norms of the gradient along them. -/
private theorem exists_pos_eventually_mul_norm_sub_le {l : Filter ℝ}
    (hp : IsNondegenerateCriticalPoint f p) (hδ : Tendsto δ l (𝓝 p)) (hγ : Tendsto γ l (𝓝 p)) :
    ∃ c > 0, ∀ᶠ t in l, c * ‖δ t - γ t‖ ≤ ‖∇ f (δ t)‖ + ‖∇ f (γ t)‖ := by
  obtain ⟨c, hc, h⟩ := hp.exists_mul_norm_sub_le_norm_gradient
  refine ⟨c, hc, ?_⟩
  filter_upwards [hδ.eventually h, hγ.eventually h] with t hδt hγt
  have htri : ‖δ t - γ t‖ ≤ ‖δ t - p‖ + ‖γ t - p‖ := by
    simpa [norm_sub_rev p] using norm_sub_le_norm_sub_add_norm_sub (δ t) p (γ t)
  nlinarith

/-- **Two trajectories between nondegenerate critical points differ by a square integrable
path.** Let `δ` and `γ` be negative gradient trajectories of a differentiable function, both from
a nondegenerate critical point `p` at `-∞` to a nondegenerate critical point `q` at `+∞`. Then
`δ - γ` lies in `L²(ℝ, E)`. The gradient need not be Lipschitz. -/
theorem memLp_two_sub (hδ : IsIntegralCurve δ fun _ x ↦ -∇ f x)
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hf : Differentiable ℝ f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hδp : Tendsto δ atBot (𝓝 p)) (hδq : Tendsto δ atTop (𝓝 q))
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    MemLp (δ - γ) 2 := by
  have henergy {η : ℝ → E} (h : IsIntegralCurve η fun _ x ↦ -∇ f x)
      (hp' : Tendsto η atBot (𝓝 p)) (hq' : Tendsto η atTop (𝓝 q)) :
      Integrable fun t ↦ ‖∇ f (η t)‖ ^ 2 :=
    h.integrable_norm_gradient_sq (fun _ ↦ hf _) (hp.contDiffAt.continuousAt.tendsto.comp hp')
      (hq.contDiffAt.continuousAt.tendsto.comp hq')
  have hg : Integrable fun t ↦ ‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2 :=
    (henergy hδ hδp hδq).add (henergy hγ hγp hγq)
  -- Near each end the squared distance is dominated by the energy densities.
  have hO {l : Filter ℝ} {r : E} (hr : IsNondegenerateCriticalPoint f r)
      (hδr : Tendsto δ l (𝓝 r)) (hγr : Tendsto γ l (𝓝 r)) :
      (fun t ↦ ‖(δ - γ) t‖ ^ 2) =O[l] fun t ↦ ‖∇ f (δ t)‖ ^ 2 + ‖∇ f (γ t)‖ ^ 2 := by
    obtain ⟨c, hc, h⟩ := exists_pos_eventually_mul_norm_sub_le hr hδr hγr
    refine Asymptotics.IsBigO.of_bound (2 / c ^ 2) ?_
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), Pi.sub_apply,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by positivity) ht,
      sq_nonneg (‖∇ f (δ t)‖ - ‖∇ f (γ t)‖)]
  have hcont : Continuous (δ - γ) := hδ.continuous.sub hγ.continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hloc : LocallyIntegrable (fun t ↦ ‖(δ - γ) t‖ ^ 2) volume :=
    (hcont.norm.pow 2).locallyIntegrable
  exact hloc.integrable_of_isBigO_atBot_atTop (hO hp hδp hγp) (hg.integrableAtFilter _)
    (hO hq hδq hγq) (hg.integrableAtFilter _)

/-- **Two trajectories between nondegenerate critical points differ by a `W^{1,2}` path.** Let
`δ` and `γ` be negative gradient trajectories of a differentiable function, both from a
nondegenerate critical point `p` at `-∞` to a nondegenerate critical point `q` at `+∞`. Then
`δ - γ` is the continuous representative of a unique element of `W^{1,2}(ℝ, E)`: both the
difference and its derivative `∇f(γ) - ∇f(δ)` are square integrable. The gradient need not be
Lipschitz. -/
theorem existsUnique_toZeroAtInfty_eq_sub (hδ : IsIntegralCurve δ fun _ x ↦ -∇ f x)
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hf : Differentiable ℝ f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hδp : Tendsto δ atBot (𝓝 p)) (hδq : Tendsto δ atTop (𝓝 q))
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    ∃! ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ := by
  have hgrad {η : ℝ → E} (h : IsIntegralCurve η fun _ x ↦ -∇ f x) (hp' : Tendsto η atBot (𝓝 p))
      (hq' : Tendsto η atTop (𝓝 q)) : MemLp (fun t ↦ ∇ f (η t)) 2 :=
    h.memLp_two_gradient (fun _ ↦ hf _) (hp.contDiffAt.continuousAt.tendsto.comp hp')
      (hq.contDiffAt.continuousAt.tendsto.comp hq')
  -- `δ - γ` solves `v' = g` with `g = -∇f(δ) + ∇f(γ)`, which is the trajectory equation for
  -- the zero coefficient.
  obtain ⟨ξ, -, hξ⟩ := exists_trajectoryOperator_ae_eq_of_hasDerivAt (p := 2)
    (A := fun _ ↦ 0) (AL := 0) (Lp.coeFn_zero _ _ _)
    (g := fun t ↦ -∇ f (δ t) - -∇ f (γ t)) (fun s ↦ by simpa using (hδ s).sub (hγ s))
    (hδ.memLp_two_sub hγ hf hp hq hδp hδq hγp hγq)
    ((hgrad hδ hδp hδq).neg.sub (hgrad hγ hγp hγq).neg)
  have hξv : ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ :=
    coe_toZeroAtInfty_eq_of_ae_eq _ (hδ.continuous.sub hγ.continuous) (by simpa using hξ)
  exact ⟨ξ, hξv, fun η hη ↦ toZeroAtInfty_injective ENNReal.ofNat_ne_top
    (DFunLike.coe_injective (hη.trans hξv.symm))⟩

/-- Adding a `W^{1,2}` path to a path tending to `p` at `-∞` gives a path tending to `p`. -/
private theorem tendsto_add_toZeroAtInfty_atBot (hγp : Tendsto γ atBot (𝓝 p))
    (ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Tendsto (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)) atBot (𝓝 p) := by
  have h := hγp.add ((zero_at_infty (toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)).mono_left
    atBot_le_cocompact)
  rwa [add_zero] at h

/-- Adding a `W^{1,2}` path to a path tending to `q` at `+∞` gives a path tending to `q`. -/
private theorem tendsto_add_toZeroAtInfty_atTop (hγq : Tendsto γ atTop (𝓝 q))
    (ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Tendsto (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)) atTop (𝓝 q) := by
  have h := hγq.add ((zero_at_infty (toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)).mono_left
    atTop_le_cocompact)
  rwa [add_zero] at h

variable {K : ℝ≥0}

/-- **A point of the Sobolev moduli is an orbit minus the reference path.** For a function with
globally Lipschitz gradient, if `γ + ξ` is a negative gradient trajectory, then
`ξ = φ(·, γ 0 + ξ 0) - γ`, where `φ` is the negative gradient flow: the path `ξ` is determined
by the value of `γ + ξ` at time `0`. -/
theorem toZeroAtInfty_eq_negativeGradientFlow_sub (hL : LipschitzWith K (∇ f))
    {ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (hξ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
      fun _ x ↦ -∇ f x) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) =
      (fun t ↦ negativeGradientFlow f hL t
        (γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)) -
        γ := by
  ext t
  have h := eq_negativeGradientFlow f hL hξ t
  simp only [Pi.add_apply] at h
  simp only [Pi.sub_apply, ← h, add_sub_cancel_left]

/-- **The Sobolev moduli of trajectories is the stable–unstable intersection.** Let `f` be a
differentiable function with globally Lipschitz gradient, with negative gradient flow `φ`, and let
`γ` be a negative gradient trajectory from a nondegenerate critical point `p` at `-∞` to a
nondegenerate critical point `q` at `+∞`. Then evaluation at time `0`, `ξ ↦ γ 0 + ξ 0`, maps the
set of `ξ ∈ W^{1,2}(ℝ, E)` for which `γ + ξ` is again a negative gradient trajectory bijectively
onto `W^u(p) ∩ W^s(q)`. -/
theorem bijOn_add_toZeroAtInfty_zero (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x)
    (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x}
      (_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ h ↦ ?_, fun x hx ↦ ?_⟩
  · -- The orbit of the value at time `0` is the trajectory `γ + ξ`, which keeps the limits.
    have horbit : (fun t ↦ negativeGradientFlow f hL t
        (γ 0 + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ 0)) =
        γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) :=
      funext fun t ↦ (eq_negativeGradientFlow f hL hξ t).symm
    exact ⟨by simpa only [_root_.Flow.mem_unstableSet, horbit] using
        tendsto_add_toZeroAtInfty_atBot hγp ξ,
      by simpa only [_root_.Flow.mem_stableSet, horbit] using
        tendsto_add_toZeroAtInfty_atTop hγq ξ⟩
  · -- Paths with the same value at time `0` are the same orbit minus `γ`.
    refine toZeroAtInfty_injective ENNReal.ofNat_ne_top (DFunLike.coe_injective ?_)
    rw [toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₁,
      toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₂]
    exact congrArg (fun x ↦ (fun t ↦ negativeGradientFlow f hL t x) - γ) h
  · -- The orbit of `x` is a trajectory from `p` to `q`, hence `γ` plus a `W^{1,2}` path.
    have hδ : IsIntegralCurve (fun t ↦ negativeGradientFlow f hL t x) fun _ y ↦ -∇ f y :=
      (isNegativeGradient_negativeGradientFlow f hL).isIntegralCurve x
    obtain ⟨ξ, hξ, -⟩ := hδ.existsUnique_toZeroAtInfty_eq_sub hγ hf hp hq
      (_root_.Flow.mem_unstableSet.1 hx.1) (_root_.Flow.mem_stableSet.1 hx.2) hγp hγq
    have hξ' : γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) =
        fun t ↦ negativeGradientFlow f hL t x := by
      rw [hξ, add_sub_cancel]
    refine ⟨ξ, ?_, ?_⟩
    · rw [mem_ofPred_eq, hξ']
      exact hδ
    · have h0 := congrFun hξ' 0
      rw [Pi.add_apply, _root_.Flow.map_zero_apply] at h0
      exact h0

end IsIntegralCurve
