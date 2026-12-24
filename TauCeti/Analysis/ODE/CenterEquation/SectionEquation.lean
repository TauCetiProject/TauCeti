/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
public import TauCeti.Analysis.ODE.CenterEquation.NonlinearRemainder

import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.IntervalIntegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The trajectory equation in an affine chart at a degenerate end

Let `u` be a reference curve with a degenerate end, such as a polynomial reference germ, and let
`W_u` and `L_u` be the weighted spaces of that end. In the affine chart `x ↦ u + x` on a ball of
`W_u`, the equation `v' + n(v) = 0` of the trajectories of a vector field `-n` becomes

`r + (∂_s + B) x + N(x) = 0` in `L_u`,

where `r = u' + n(u)` is the residual of the reference curve, `B = dn(u)` the linearization along it
and `N` the quadratic remainder (`TauCeti.nonlinearRemainder`). This file proves that the two
equations are equivalent
(`TauCeti.DegenerateEndWeight.add_linearizedCLM_add_pointwiseMap_eq_zero_iff`): an element `x` of
the ball solves the equation in `L_u` exactly when `u + x` is a differentiable solution of
`v' = -n(v)`. Elements of `W_u` are only weakly differentiable, so one direction is a regularity
statement: the weak derivative of a solution is continuous.

Together with a bounded right inverse `Q` of the linearized operator `∂_s + B : W_u → L_u`, the
quadratic correction argument then produces trajectories near a reference curve whose residual is
small in `L_u` (`TauCeti.DegenerateEndWeight.exists_mem_range_forall_hasDerivAt`), unique in the
range of `Q` on small balls (`TauCeti.DegenerateEndWeight.eq_of_forall_hasDerivAt`). The correction
`x` satisfies `σ^{1/2} x → 0` at both ends
(`TauCeti.DegenerateEndWeight.tendsto_sqrt_weight_smul_evalCLM_cocompact`), so the trajectory
`u + x` has the ends of the reference curve. The existence of the right inverse is a hypothesis
here.

The model is that of `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace`: curves and sections take
values in a fixed Banach space `E`, on which `n` is differentiable near the reference curve.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Distributions
open scoped ENNReal ContDiff NNReal

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (w : DegenerateEndWeight E) (q : ℝ≥0∞) [Fact (1 ≤ q)]

omit [CompleteSpace E] in
/-- A class in `L^q`, divided by the continuous positive function `σ^{1/2}`, is locally
integrable. -/
private theorem locallyIntegrable_inv_sqrt_weight_smul (g : Lp E q (volume : Measure ℝ)) :
    LocallyIntegrable (fun s ↦ (√(w.weight s))⁻¹ • g s) volume :=
  ((Lp.memLp g).locallyIntegrable Fact.out).continuous_smul
    (w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne')

omit [CompleteSpace E] in
/-- A class in `L^q`, divided by the continuous positive function `σ^{1/2}`, is integrable on
bounded intervals. -/
private theorem intervalIntegrable_inv_sqrt_weight_smul (g : Lp E q (volume : Measure ℝ))
    (a b : ℝ) : IntervalIntegrable (fun s ↦ (√(w.weight s))⁻¹ • g s) volume a b :=
  ((w.locallyIntegrable_inv_sqrt_weight_smul q g).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

/-! ### The linearized operator on sections -/

section Linearized

variable {B : ℝ → E →L[ℝ] E} {K : ℝ}

/-- **The zeroth-order operator `B : W_u → L_u` acts pointwise on sections**: the first component of
`B x` is the class of `σ^{1/2} B x`. -/
theorem coeFn_pointwiseCLM_zero (hB : ContDiff ℝ ∞ B) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q) :
    (w.pointwiseCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 =ᵐ[volume]
      fun s ↦ √(w.weight s) • B s (w.evalCLM q s x) := by
  refine w.coeFn_apply_eq_of_forall_toWeightedSobolev q
    (PiLp.proj 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 ∘L (w.weightedLp q).subtypeL ∘L
      w.pointwiseCLM q hB) (S := fun s ↦ √(w.weight s) • B s) (fun ξ ↦ ?_) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    w.pointwiseCLM_toWeightedSobolev q hB hBK hPB, Submodule.subtypeL_apply, coe_toWeightedLp,
    PiLp.proj_apply, weightedLpEmbedding_apply_zero]
  refine (TestFunction.coeFn_ambientToLp _).trans (.of_eq (funext fun s ↦ ?_))
  simp

/-- **The linearized operator `∂_s + B : W_u → L_u` in weak form.** The first component of
`(∂_s + B) x`, divided by `σ^{1/2}`, integrates to the increment of the section of `x` plus the
integral of `B x`. -/
theorem intervalIntegral_inv_sqrt_weight_smul_linearizedCLM (hB : ContDiff ℝ ∞ B)
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q)
    (a b : ℝ) :
    ∫ s in a..b, (√(w.weight s))⁻¹ •
      (w.linearizedCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x) := by
  rw [← w.intervalIntegral_inv_sqrt_weight_smul_derivCLM q hρ hP, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add
        ((w.derivCLM q x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0)
        ((w.pointwiseCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0),
      w.coeFn_pointwiseCLM_zero q hB hBK hPB x] with s h₁ h₂ _
    rw [linearizedCLM_eq_add, add_apply, Submodule.coe_add, PiLp.add_apply, h₁, Pi.add_apply, h₂,
      smul_add, smul_smul _ _ (B s _), inv_mul_cancel₀ (w.sqrt_weight_pos s).ne', one_smul]
  · exact w.intervalIntegrable_inv_sqrt_weight_smul q _ a b
  · exact (hB.continuous.clm_apply (w.continuous_evalCLM_apply q x)).intervalIntegrable a b

end Linearized

/-! ### The trajectory equation -/

section Equation

variable {σ₀ M L r K : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s) (hPM : ∀ s, ‖w.proj s‖ ≤ M)
  (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
  (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s))
  {n : E → E} {u : ℝ → E} (hu : ContDiff ℝ 1 u)
  (hn : ∀ s, ∀ z ∈ closedBall (u s) r, DifferentiableAt ℝ n z)
  (hn' : ∀ s, ∀ z ∈ closedBall (u s) r, ‖fderiv ℝ n z - fderiv ℝ n (u s)‖ ≤ L * ‖z - u s‖)
  (hB : ContDiff ℝ ∞ fun s ↦ fderiv ℝ n (u s)) (hBK : ∀ s, ‖fderiv ℝ n (u s)‖ ≤ K)
  (hPB : ∀ s, w.weight s * ‖w.proj s ∘L fderiv ℝ n (u s)‖ ≤ K * √(w.weight s))
  (hq : q ≠ ⊤) (h₀ : MemLp (fun s ↦ √(w.weight s) • (deriv u s + n (u s))) q volume)
  (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (deriv u s + n (u s))) q volume)
include hσ₀ hσ hn

/-- For `x` in the ball of radius `σ₀^{1/2} r` of `W_u`, the vector field `n` is continuous along
`u + x`. -/
private theorem continuous_apply_add_evalCLM (hu : Continuous u) {x : w.weightedSobolev q}
    (hx : ‖x‖ ≤ √σ₀ * r) : Continuous fun s ↦ n (u s + w.evalCLM q s x) :=
  continuous_iff_continuousAt.2 fun s ↦
    (hn s _ (by simpa [dist_eq_norm] using
      w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx s)).continuousAt.comp
      (f := fun s ↦ u s + w.evalCLM q s x) (hu.add (w.continuous_evalCLM_apply q x)).continuousAt

include hPM hn' in
/-- The quadratic estimate for the nonlinear part of `n` along `u`, in the form of the hypothesis of
the quadratic correction argument. -/
private theorem norm_pointwiseMap_nonlinearRemainder_sub_le_toNNReal (hu : Continuous u) :
    ∀ x ∈ closedBall (0 : w.weightedSobolev q) (√σ₀ * r),
      ∀ y ∈ closedBall (0 : w.weightedSobolev q) (√σ₀ * r),
      ‖w.pointwiseMap q hq (nonlinearRemainder n u) x -
          w.pointwiseMap q hq (nonlinearRemainder n u) y‖ ≤
        (L * ((√σ₀)⁻¹ + M)).toNNReal / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := fun x hx y hy ↦ by
  refine (w.norm_pointwiseMap_nonlinearRemainder_sub_le q hσ₀ hσ hPM hu hn hn' hq
    (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy)).trans ?_
  gcongr
  exact Real.le_coe_toNNReal _

include hPM hρ hP hu hn' hBK hPB

/-- The left side of the equation `r + (∂_s + B) x + N(x) = 0` in weak form: divided by `σ^{1/2}`,
its first component integrates to the increment of `x` plus the integral of `u' + n(u + x)`. -/
private theorem intervalIntegral_inv_sqrt_weight_smul_add_linearizedCLM_add_pointwiseMap
    {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) (a b : ℝ) :
    ∫ s in a..b, (√(w.weight s))⁻¹ •
      ((w.ofMemLp q hq h₀ h₁ + w.linearizedCLM q hB x +
        w.pointwiseMap q hq (nonlinearRemainder n u) x : w.weightedLp q) :
          PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
      w.evalCLM q b x - w.evalCLM q a x +
        ∫ s in a..b, (deriv u s + n (u s + w.evalCLM q s x)) := by
  have hNc := continuousOn_nonlinearRemainder hu.continuous hn hn'
  have hN (s : ℝ) (y z : E) := norm_nonlinearRemainder_sub_le (hn s) (hn' s) (x := y) (y := z)
  have hN₀ := w.memLp_sqrt_weight_smul_apply q hσ₀ hσ hPM hNc hN (nonlinearRemainder_zero n u) hx
  have hN₁ := w.memLp_weight_smul_proj_apply q hσ₀ hσ hPM hNc hN (nonlinearRemainder_zero n u) hx
  have hBx : Continuous fun s ↦ fderiv ℝ n (u s) (w.evalCLM q s x) :=
    hB.continuous.clm_apply (w.continuous_evalCLM_apply q x)
  have hg : Continuous fun s ↦ deriv u s + n (u s + w.evalCLM q s x) :=
    (hu.continuous_deriv le_rfl).add (w.continuous_apply_add_evalCLM q hσ₀ hσ hn hu.continuous hx)
  -- the linearized part contributes the increment of `x` and the integral of `B x`
  have hD := w.intervalIntegral_inv_sqrt_weight_smul_linearizedCLM q hB hρ hP hBK hPB x a b
  rw [← sub_eq_iff_eq_add, ← intervalIntegral.integral_sub _ (hBx.intervalIntegrable a b)] at hD
  · rw [← hD, ← intervalIntegral.integral_add _ (hg.intervalIntegrable a b)]
    · refine intervalIntegral.integral_congr_ae ?_
      rw [w.pointwiseMap_eq_ofMemLp q hq hN₀ hN₁]
      set D := (w.linearizedCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0
      filter_upwards [Lp.coeFn_add (h₀.toLp _ + D) (hN₀.toLp _), Lp.coeFn_add (h₀.toLp _) D,
        h₀.coeFn_toLp, hN₀.coeFn_toLp] with s e₁ e₂ e₃ e₄ _
      rw [Submodule.coe_add, Submodule.coe_add, PiLp.add_apply, PiLp.add_apply, ofMemLp_apply_zero,
        ofMemLp_apply_zero, e₁, Pi.add_apply, e₂, Pi.add_apply, e₃, e₄, smul_add, smul_add,
        smul_smul, smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne', one_smul, one_smul,
        nonlinearRemainder_apply]
      abel
    · exact (w.intervalIntegrable_inv_sqrt_weight_smul q _ a b).sub (hBx.intervalIntegrable a b)
  · exact w.intervalIntegrable_inv_sqrt_weight_smul q _ a b

/-- **The trajectory equation in an affine chart at a degenerate end.** Let `u` be a `C¹` curve and
`n : E → E` a map that is differentiable on the closed balls of radius `r` about the points of `u`,
with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, and let the residual `u' + n(u)` lie in `L_u`. Let the
weight and the operator family vary slowly, `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖P'‖ ≤ K σ^{1/2}`,
with `σ ≥ σ₀ > 0` and `‖P‖ ≤ M`, and let the linearization `B = dn(u)` be smooth with `‖B‖ ≤ K` and
`σ ‖P B‖ ≤ K σ^{1/2}`. Then an element `x` of the ball of radius `σ₀^{1/2} r` of `W_u` solves

`(u' + n(u)) + (∂_s + B) x + N(x) = 0` in `L_u`,

with `N` the nonlinear part of `n` along `u`, if and only if `v = u + x` is differentiable with
`v' = -n(v)`. -/
theorem add_linearizedCLM_add_pointwiseMap_eq_zero_iff {x : w.weightedSobolev q}
    (hx : ‖x‖ ≤ √σ₀ * r) :
    w.ofMemLp q hq h₀ h₁ + w.linearizedCLM q hB x +
        w.pointwiseMap q hq (nonlinearRemainder n u) x = 0 ↔
      ∀ s, HasDerivAt (fun s ↦ u s + w.evalCLM q s x) (-n (u s + w.evalCLM q s x)) s := by
  have key := w.intervalIntegral_inv_sqrt_weight_smul_add_linearizedCLM_add_pointwiseMap q hσ₀ hσ
    hPM hρ hP hu hn hn' hB hBK hPB hq h₀ h₁ hx
  have hg : Continuous fun s ↦ deriv u s + n (u s + w.evalCLM q s x) :=
    (hu.continuous_deriv le_rfl).add (w.continuous_apply_add_evalCLM q hσ₀ hσ hn hu.continuous hx)
  have hu' (s : ℝ) : HasDerivAt u (deriv u s) s :=
    (hu.differentiable one_ne_zero s).hasDerivAt
  constructor
  · intro h s
    -- `x` is a primitive of the continuous function `-(u' + n(u + x))`
    have hx' : (fun s ↦ w.evalCLM q s x) = fun t ↦ w.evalCLM q 0 x -
        ∫ s in (0 : ℝ)..t, (deriv u s + n (u s + w.evalCLM q s x)) := funext fun t ↦ by
      have h0 := key 0 t
      simp only [h, ZeroMemClass.coe_zero, PiLp.zero_apply] at h0
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ 0)
        ((Lp.coeFn_zero E q volume).mono fun s _ _ ↦ by simp),
        intervalIntegral.integral_zero] at h0
      rw [eq_sub_iff_add_eq, ← sub_eq_zero, h0]
      abel
    have hd : HasDerivAt (fun s ↦ w.evalCLM q s x)
        (-(deriv u s + n (u s + w.evalCLM q s x))) s := by
      have := (hg.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub (w.evalCLM q 0 x)
      rwa [← hx'] at this
    exact ((hu' s).add hd).congr_deriv (by abel)
  · intro h
    have hd (s : ℝ) :
        HasDerivAt (fun s ↦ w.evalCLM q s x) (-(deriv u s + n (u s + w.evalCLM q s x))) s := by
      refine (((h s).sub (hu' s)).congr_deriv (by abel)).congr_of_eventuallyEq
        (.of_forall fun t ↦ ?_)
      simp
    refine w.ext_apply_zero hq (Lp.ext ?_)
    -- all interval integrals of the first component, divided by `σ^{1/2}`, vanish
    have hz := (w.locallyIntegrable_inv_sqrt_weight_smul q
      _).ae_eq_zero_of_forall_intervalIntegral_eq_zero fun a b ↦ by
      refine (key a b).trans ?_
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hg.neg.intervalIntegrable a b), intervalIntegral.integral_neg, neg_add_cancel]
    filter_upwards [hz, Lp.coeFn_zero E q volume] with s hs hs₀
    exact ((smul_eq_zero.1 hs).resolve_left (inv_ne_zero (w.sqrt_weight_pos s).ne')).trans hs₀.symm

variable {C : ℝ≥0} {Q : w.weightedLp q →L[ℝ] w.weightedSobolev q}
  (hDQ : ∀ y, w.linearizedCLM q hB (Q y) = y) (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖)
include hDQ hQ

/-- **Trajectories near a reference curve with small residual.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.add_linearizedCLM_add_pointwiseMap_eq_zero_iff`, let `Q` be a right
inverse of the linearized operator `∂_s + B : W_u → L_u` with `‖Q y‖ ≤ C ‖y‖`, and let `e` be the
residual `u' + n(u)` in `L_u`. If `2 C ‖e‖ ≤ σ₀^{1/2} r` and `2 C² L (σ₀^{-1/2} + M) ‖e‖ < 1`, there
is an `x` in the range of `Q` with `‖x‖_{W_u} ≤ 2 C ‖e‖_{L_u}` such that `v = u + x` is
differentiable with `v' = -n(v)`. -/
theorem exists_mem_range_forall_hasDerivAt
    (hδ : 2 * C * ‖w.ofMemLp q hq h₀ h₁‖ ≤ √σ₀ * r)
    (he : 2 * C ^ 2 * (L * ((√σ₀)⁻¹ + M)) * ‖w.ofMemLp q hq h₀ h₁‖ < 1) :
    ∃ x ∈ range Q, ‖x‖ ≤ 2 * C * ‖w.ofMemLp q hq h₀ h₁‖ ∧
      ∀ s, HasDerivAt (fun s ↦ u s + w.evalCLM q s x) (-n (u s + w.evalCLM q s x)) s := by
  obtain ⟨x, hxQ, hx, hxe⟩ := exists_mem_range_norm_le_add_add_eq_zero
    (D := w.linearizedCLM q hB) (N := w.pointwiseMap q hq (nonlinearRemainder n u))
    (L := (L * ((√σ₀)⁻¹ + M)).toNNReal) hDQ hQ
    (w.norm_pointwiseMap_nonlinearRemainder_sub_le_toNNReal q hσ₀ hσ hPM hn hn' hq hu.continuous)
    (w.pointwiseMap_zero q hq (nonlinearRemainder_zero n u)) hδ (by
      rcases le_total 0 (L * ((√σ₀)⁻¹ + M)) with h | h
      · rwa [Real.coe_toNNReal _ h]
      · simp [Real.toNNReal_of_nonpos h])
  exact ⟨x, hxQ, hx, (w.add_linearizedCLM_add_pointwiseMap_eq_zero_iff q hσ₀ hσ hPM hρ hP hu hn hn'
    hB hBK hPB hq h₀ h₁ (hx.trans hδ)).1 hxe⟩

include h₀ h₁ hq

/-- **Uniqueness of the trajectory in the range of the right inverse.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.exists_mem_range_forall_hasDerivAt`, let `R ≤ σ₀^{1/2} r` with
`C L (σ₀^{-1/2} + M) R < 1`. Two elements `x` and `y` of the range of `Q`, of norm at most `R`, for
which `u + x` and `u + y` both solve `v' = -n(v)`, are equal. -/
theorem eq_of_forall_hasDerivAt {R : ℝ} (hRr : R ≤ √σ₀ * r)
    (hR : C * (L * ((√σ₀)⁻¹ + M)) * R < 1) {x y : w.weightedSobolev q} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) (hxQ : x ∈ range Q) (hyQ : y ∈ range Q)
    (hxu : ∀ s, HasDerivAt (fun s ↦ u s + w.evalCLM q s x) (-n (u s + w.evalCLM q s x)) s)
    (hyu : ∀ s, HasDerivAt (fun s ↦ u s + w.evalCLM q s y) (-n (u s + w.evalCLM q s y)) s) :
    x = y := by
  have hiff {z : w.weightedSobolev q} (hz : ‖z‖ ≤ R) :=
    w.add_linearizedCLM_add_pointwiseMap_eq_zero_iff q hσ₀ hσ hPM hρ hP hu hn hn' hB hBK hPB hq h₀
      h₁ (hz.trans hRr)
  refine eq_of_add_add_eq_zero (D := w.linearizedCLM q hB)
    (N := w.pointwiseMap q hq (nonlinearRemainder n u))
    (L := (L * ((√σ₀)⁻¹ + M)).toNNReal) hDQ hQ
    (w.norm_pointwiseMap_nonlinearRemainder_sub_le_toNNReal q hσ₀ hσ hPM hn hn' hq hu.continuous)
    hRr ?_ hx hy hxQ ((hiff hx).2 hxu) hyQ ((hiff hy).2 hyu)
  rcases le_total 0 (L * ((√σ₀)⁻¹ + M)) with h | h
  · rwa [Real.coe_toNNReal _ h]
  · simp [Real.toNNReal_of_nonpos h]

end Equation

end DegenerateEndWeight

end TauCeti
