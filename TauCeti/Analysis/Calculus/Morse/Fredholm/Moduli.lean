/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Sobolev.GraphStep.ZeroAtInfty
import TauCeti.Analysis.Calculus.Morse.Energy
import TauCeti.Analysis.Calculus.Morse.Orbit.SquareIntegrable
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel

/-!
# The Sobolev moduli of connecting trajectories and the stable–unstable intersection

Let `f` be a function on a real Hilbert space `E` and `γ` a negative gradient trajectory,
`γ' = -∇f(γ)`, from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical point
`q` at `+∞`. Morse homology describes the trajectories from `p` to `q` in two ways.

* In the finite-dimensional flow model they are the points of `W^u(p) ∩ W^s(q)`, the points whose
  orbit under the negative gradient flow tends to `p` in backward and to `q` in forward time.
* In Schwarz's functional-analytic model they are the paths `ξ ∈ W^{1,2}(ℝ, E)` for which
  `γ + ξ` is again a negative gradient trajectory. Here `ξ` is read through its continuous
  representative `TauCeti.WeakDerivStep.toZeroAtInfty`. When `E` is proper and `∇f` is locally
  Lipschitz, this set is the zero set of the trajectory section
  `TauCeti.WeakDerivStep.boundedTrajectorySection` of `-∇f` around `γ`
  (`TauCeti.WeakDerivStep.boundedTrajectorySection_eq_zero_iff`). For `C²` functions `f` the
  linearization of this section at `ξ = 0` is the operator `ξ ↦ ξ' + Hess f(γ) ξ`, which Schwarz
  shows is Fredholm when `E` is finite-dimensional. This file uses none of these hypotheses.

This file identifies the two sets, through the evaluation `ξ ↦ γ 0 + ξ 0` of the trajectory
`γ + ξ` at time `0`.

**Connecting trajectories differ by a `W^{1,2}` path.** If `δ` is another negative gradient
trajectory from `p` to `q`, then `δ - γ` is the continuous representative of a unique element of
`W^{1,2}(ℝ, E)` (`IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`). Since the energy
`f p - f q` of a trajectory is finite, `δ - γ` lies in `L²` (`IsIntegralCurve.memLp_two_sub`) and
so does its derivative `∇f(γ) - ∇f(δ)` (`IsIntegralCurve.memLp_two_gradient_of_tendsto`); both
estimates are in `Morse.Energy`. No Lipschitz bound on the gradient is used.

**Evaluation is a bijection.** When the gradient is globally Lipschitz, so that the negative
gradient flow `φ` exists, the evaluation at time `0` maps the set of `ξ ∈ W^{1,2}(ℝ, E)` for which
`γ + ξ` is a negative gradient trajectory bijectively onto `W^u(p) ∩ W^s(q)`
(`IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`). It lands there because `ξ` vanishes at `±∞`, and
it is injective because a trajectory is the orbit of its value at time `0`
(`IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`, which also describes the inverse);
the orbit of a point of `W^u(p) ∩ W^s(q)` is a trajectory from `p` to `q`, so by the first part it
is `γ + ξ` for some `ξ ∈ W^{1,2}(ℝ, E)`. The evaluation is the restriction of a continuous map on
`W^{1,2}(ℝ, E)`, since the continuous representative is bounded by the Sobolev norm.

**Evaluation is a homeomorphism.** Its inverse is continuous as well, so the two descriptions of
the trajectories agree as topological spaces (`IsIntegralCurve.sobolevModuliHomeomorph`). On the
moduli the `W^{1,2}` distance is controlled by the `L²` distance, because the derivative of
`ξ₁ - ξ₂` is the difference of the negative gradients along the trajectories `γ + ξ₁` and
`γ + ξ₂` (`IsIntegralCurve.norm_sub_sq_le_mul_integral`). The `L²` distance of the orbits of two
points of `W^u(p) ∩ W^s(q)` tends to `0` as the points approach each other, by the energy estimates
for the tails of trajectories near nondegenerate critical points in `Morse.Orbit.SquareIntegrable`
(`Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`).

## Main results

* `IsIntegralCurve.existsUnique_toZeroAtInfty_eq_sub`: two negative gradient trajectories from
  `p` to `q` differ by a unique element of `W^{1,2}(ℝ, E)`.
* `IsIntegralCurve.toZeroAtInfty_eq_negativeGradientFlow_sub`: if `γ + ξ` is a negative gradient
  trajectory, then `ξ` is the orbit of `γ 0 + ξ 0` minus `γ`.
* `IsIntegralCurve.bijOn_add_toZeroAtInfty_zero`: the evaluation at time `0` is a bijection from
  the Sobolev moduli onto `W^u(p) ∩ W^s(q)`.
* `IsIntegralCurve.norm_sub_sq_le_mul_integral`: on the Sobolev moduli,
  `‖ξ₁ - ξ₂‖² ≤ (1 + K²) ∫ ‖ξ₁ t - ξ₂ t‖²` for a `K`-Lipschitz gradient.
* `IsIntegralCurve.sobolevModuliHomeomorph`: the evaluation at time `0` is a homeomorphism from the
  Sobolev moduli onto `W^u(p) ∩ W^s(q)`.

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

/-- **Two trajectories between nondegenerate critical points differ by a `W^{1,2}` path.** Let
`δ` and `γ` be negative gradient trajectories of a function differentiable along both, from a
nondegenerate critical point `p` at `-∞` to a nondegenerate critical point `q` at `+∞`. Then
`δ - γ` is the continuous representative of a unique element of `W^{1,2}(ℝ, E)`: both the
difference and its derivative `∇f(γ) - ∇f(δ)` are square integrable. The gradient need not be
Lipschitz. -/
theorem existsUnique_toZeroAtInfty_eq_sub (hδ : IsIntegralCurve δ fun _ x ↦ -∇ f x)
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hδf : ∀ t, DifferentiableAt ℝ f (δ t))
    (hγf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hδp : Tendsto δ atBot (𝓝 p)) (hδq : Tendsto δ atTop (𝓝 q))
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    ∃! ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ := by
  -- `δ - γ` solves `v' = g` with `g = -∇f(δ) + ∇f(γ)`, which is the trajectory equation for
  -- the zero coefficient.
  obtain ⟨ξ, -, hξ⟩ := exists_trajectoryOperator_ae_eq_of_hasDerivAt (p := 2)
    (A := fun _ ↦ 0) (AL := 0) (Lp.coeFn_zero _ _ _)
    (g := fun t ↦ -∇ f (δ t) - -∇ f (γ t)) (fun s ↦ by simpa using (hδ s).sub (hγ s))
    (hδ.memLp_two_sub hγ hδf hγf hp hq hδp hδq hγp hγq)
    ((hδ.memLp_two_gradient_of_tendsto hδf hp.contDiffAt.continuousAt hq.contDiffAt.continuousAt
      hδp hδq).neg.sub
      (hγ.memLp_two_gradient_of_tendsto hγf hp.contDiffAt.continuousAt hq.contDiffAt.continuousAt
        hγp hγq).neg)
  have hξv : ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ) = δ - γ :=
    coe_toZeroAtInfty_eq_of_ae_eq _ (hδ.continuous.sub hγ.continuous) (by simpa using hξ)
  exact ⟨ξ, hξv, fun η hη ↦ toZeroAtInfty_injective ENNReal.ofNat_ne_top
    (DFunLike.coe_injective (hη.trans hξv.symm))⟩

/-- Adding a `W^{1,2}` path to a path tending to `r` along a filter `l` at infinity gives a path
tending to `r` along `l`. -/
private theorem tendsto_add_toZeroAtInfty {l : Filter ℝ} {r : E} (hl : l ≤ cocompact ℝ)
    (hγr : Tendsto γ l (𝓝 r))
    (ξ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    Tendsto (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)) l (𝓝 r) := by
  have h := hγr.add ((zero_at_infty (toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)).mono_left hl)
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
        tendsto_add_toZeroAtInfty atBot_le_cocompact hγp ξ,
      by simpa only [_root_.Flow.mem_stableSet, horbit] using
        tendsto_add_toZeroAtInfty atTop_le_cocompact hγq ξ⟩
  · -- Paths with the same value at time `0` are the same orbit minus `γ`.
    refine toZeroAtInfty_injective ENNReal.ofNat_ne_top (DFunLike.coe_injective ?_)
    rw [toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₁,
      toZeroAtInfty_eq_negativeGradientFlow_sub hL hξ₂]
    exact congrArg (fun x ↦ (fun t ↦ negativeGradientFlow f hL t x) - γ) h
  · -- The orbit of `x` is a trajectory from `p` to `q`, hence `γ` plus a `W^{1,2}` path.
    have hδ : IsIntegralCurve (fun t ↦ negativeGradientFlow f hL t x) fun _ y ↦ -∇ f y :=
      (isNegativeGradient_negativeGradientFlow f hL).isIntegralCurve x
    obtain ⟨ξ, hξ, -⟩ := hδ.existsUnique_toZeroAtInfty_eq_sub hγ (fun _ ↦ hf _) (fun _ ↦ hf _) hp hq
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

/-- A trajectory of the negative gradient field of a function with Lipschitz gradient is `C¹`. -/
private theorem contDiff_one_of_isIntegralCurve (hL : LipschitzWith K (∇ f)) {v : ℝ → E}
    (hv : IsIntegralCurve v fun _ x ↦ -∇ f x) : ContDiff ℝ 1 v := by
  simpa using contDiff_succ_of_hasDerivAt (n := 0) (X := fun _ y ↦ -∇ f y)
    (contDiff_zero.2 (hL.continuous.neg.comp continuous_snd)) hv

/-- **On the Sobolev moduli the `W^{1,2}` distance is controlled by the `L²` distance.** For a
function whose gradient is `K`-Lipschitz, if `γ + ξ₁` and `γ + ξ₂` are negative gradient
trajectories, then `‖ξ₁ - ξ₂‖² ≤ (1 + K²) ∫ ‖ξ₁ t - ξ₂ t‖²`, where `ξᵢ t` are the values of the
continuous representatives. The derivative of `ξ₁ - ξ₂` is `∇f(γ + ξ₂) - ∇f(γ + ξ₁)`, whose norm
is at most `K ‖ξ₁ - ξ₂‖`. -/
theorem norm_sub_sq_le_mul_integral (hL : LipschitzWith K (∇ f))
    {ξ₁ ξ₂ : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (h₁ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁))
      fun _ x ↦ -∇ f x)
    (h₂ : IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂))
      fun _ x ↦ -∇ f x) :
    ‖ξ₁ - ξ₂‖ ^ 2 ≤ (1 + (K : ℝ) ^ 2) *
      ∫ t, ‖toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₁ t -
        toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₂ t‖ ^ 2 := by
  set w : ℝ → E := fun t ↦ toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₁ t -
    toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ₂ t with hw
  -- `w` is the difference of the two trajectories, a `C¹` representative of `ξ₁ - ξ₂`.
  have hwγ : w = (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁)) -
      (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂)) := by
    ext t
    simp [hw]
  have hprev : ⇑(prev _ (ξ₁ - ξ₂)) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w := by
    have h := prev_ae_eq_toZeroAtInfty (F := E) ENNReal.ofNat_ne_top (ξ₁ - ξ₂)
    rw [map_sub, FunLike.coe_sub] at h
    exact h.filter_mono ae_restrict_le
  have hcd : ContDiff ℝ 1 w := hwγ ▸
    (contDiff_one_of_isIntegralCurve hL h₁).sub (contDiff_one_of_isIntegralCurve hL h₂)
  have hint : Integrable fun t ↦ ‖w t‖ ^ 2 := by
    have h := (Lp.memLp (prev _ (ξ₁ - ξ₂))).ae_eq hprev
    rw [Opens.coe_top, Measure.restrict_univ] at h
    exact h.integrable_norm_pow two_ne_zero
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, norm_prev_sq_eq_integral hprev,
    norm_weakFDeriv_sq_eq_integral hcd hprev, add_mul, one_mul, ← integral_const_mul]
  refine add_le_add le_rfl (integral_mono_of_nonneg (ae_of_all _ fun t ↦ by positivity)
    (hint.const_mul _) (ae_of_all _ fun t ↦ ?_))
  -- The derivative of `w` is the difference of the negative gradients along the trajectories.
  have hderiv : deriv w t = -∇ f ((γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₁)) t) -
      -∇ f ((γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ₂)) t) := by
    rw [hwγ]
    exact ((h₁ t).sub (h₂ t)).deriv
  beta_reduce
  rw [hderiv, ← mul_pow, neg_sub_neg, ← dist_eq_norm]
  gcongr
  refine (hL.dist_le_mul _ _).trans_eq ?_
  rw [dist_comm, dist_eq_norm, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]

/-- Evaluation at time `0` maps the Sobolev moduli to `W^u(p) ∩ W^s(q)` continuously. -/
private theorem continuous_bijOn_add_toZeroAtInfty_zero_equiv {S : Set E}
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x} S) :
    Continuous (h.equiv _) :=
  Continuous.restrict h.mapsTo <| continuous_const.add <|
    ((continuous_eval_const 0).comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
      (toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top).continuous
/-- The inverse of evaluation at time `0` sends a point `x` of `W^u(p) ∩ W^s(q)` to the orbit of
`x` minus `γ`. -/
private theorem toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm
    (hL : LipschitzWith K (∇ f)) {S : Set E}
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x} S) (x : S) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ((h.equiv _).symm x : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))) =
      (fun t ↦ negativeGradientFlow f hL t x) - γ := by
  have hx : γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top
      ((h.equiv _).symm x : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) 0 = x :=
    congrArg Subtype.val ((h.equiv _).apply_symm_apply x)
  rw [toZeroAtInfty_eq_negativeGradientFlow_sub hL ((h.equiv _).symm x).property, hx]

/-- The inverse of evaluation at time `0` is continuous from `W^u(p) ∩ W^s(q)` to the Sobolev
moduli: by `IsIntegralCurve.norm_sub_sq_le_mul_integral` the `W^{1,2}` distance of two points of
the moduli is controlled by the `L²` distance of the orbits, which tends to `0` by
`Flow.IsNegativeGradient.tendsto_integral_norm_sub_sq`. -/
private theorem continuous_bijOn_add_toZeroAtInfty_zero_equiv_symm (hf : Differentiable ℝ f)
    (hL : LipschitzWith K (∇ f)) (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q)
    (h : BijOn (fun ξ ↦ γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0)
      {ξ : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          fun _ x ↦ -∇ f x}
      (_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q)) :
    Continuous (h.equiv _).symm := by
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
  rw [ContinuousAt, Function.comp_apply, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y : ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
      _root_.Flow.stableSet (negativeGradientFlow f hL) q) ↦
        ∫ t, ‖negativeGradientFlow f hL t y - negativeGradientFlow f hL t x‖ ^ 2) (𝓝 x) (𝓝 0) :=
    (tendsto_nhdsWithin_iff_subtype x.property _ _).1
    ((isNegativeGradient_negativeGradientFlow f hL).tendsto_integral_norm_sub_sq hf hp hq
      x.property)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    (((hlim.const_mul (1 + (K : ℝ) ^ 2)).sqrt).trans_eq (by simp))
  have hb := norm_sub_sq_le_mul_integral hL ((h.equiv _).symm y).property
    ((h.equiv _).symm x).property
  rw [toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL h y,
    toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL h x] at hb
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hb
  simpa only [Function.comp_apply, abs_norm] using Real.abs_le_sqrt hb

/-- **The Sobolev moduli of trajectories is homeomorphic to the stable–unstable intersection.**
Let `f` be a differentiable function with globally Lipschitz gradient, with negative gradient
flow `φ`, and let `γ` be a negative gradient trajectory from a nondegenerate critical point `p`
at `-∞` to a nondegenerate critical point `q` at `+∞`. Evaluation at time `0`,
`ξ ↦ γ 0 + ξ 0`, is a homeomorphism from the set of `ξ ∈ W^{1,2}(ℝ, E)` for which `γ + ξ` is a
negative gradient trajectory, with the topology of `W^{1,2}(ℝ, E)`, onto `W^u(p) ∩ W^s(q)`, with
the topology of `E`. Its inverse sends `x` to the orbit of `x` minus `γ`
(`IsIntegralCurve.toZeroAtInfty_sobolevModuliHomeomorph_symm_apply`). -/
noncomputable def sobolevModuliHomeomorph (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x)
    (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) :
    {ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
        fun _ x ↦ -∇ f x} ≃ₜ
      ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
        _root_.Flow.stableSet (negativeGradientFlow f hL) q) where
  toEquiv := (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq).equiv _
  continuous_toFun := continuous_bijOn_add_toZeroAtInfty_zero_equiv _
  continuous_invFun := continuous_bijOn_add_toZeroAtInfty_zero_equiv_symm hf hL hp hq
    (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq)

variable (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hf : Differentiable ℝ f)
  (hL : LipschitzWith K (∇ f)) (hp : IsNondegenerateCriticalPoint f p)
  (hq : IsNondegenerateCriticalPoint f q) (hγp : Tendsto γ atBot (𝓝 p))
  (hγq : Tendsto γ atTop (𝓝 q))

/-- The homeomorphism `IsIntegralCurve.sobolevModuliHomeomorph` is evaluation at time `0`. -/
theorem coe_sobolevModuliHomeomorph_apply
    (ξ : {ξ : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
      IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
        fun _ x ↦ -∇ f x}) :
    (sobolevModuliHomeomorph hγ hf hL hp hq hγp hγq ξ : E) =
      γ 0 + toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top ξ 0 :=
  (rfl)

/-- The inverse of `IsIntegralCurve.sobolevModuliHomeomorph` sends a point `x` of
`W^u(p) ∩ W^s(q)` to the path whose continuous representative is the orbit of `x` minus `γ`. -/
theorem toZeroAtInfty_sobolevModuliHomeomorph_symm_apply
    (x : ↥(_root_.Flow.unstableSet (negativeGradientFlow f hL) p ∩
      _root_.Flow.stableSet (negativeGradientFlow f hL) q)) :
    ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top
        ((sobolevModuliHomeomorph hγ hf hL hp hq hγp hγq).symm x : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))) =
      (fun t ↦ negativeGradientFlow f hL t x) - γ :=
  toZeroAtInfty_bijOn_add_toZeroAtInfty_zero_equiv_symm hL
    (bijOn_add_toZeroAtInfty_zero hγ hf hL hp hq hγp hγq) x
end IsIntegralCurve
