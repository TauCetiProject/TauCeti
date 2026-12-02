/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.Nonautonomous
public import TauCeti.Analysis.ODE.Propagator
import Mathlib.Analysis.Calculus.FDeriv.Partial
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.Propagator.ParameterContinuity

/-!
# The variational equation of a nonautonomous flow

Let `v : ℝ → E → E` be a time-dependent vector field on a Banach space which is continuous in
time, Lipschitz in space uniformly in time, and differentiable in space with a derivative
`Dv_t(x)` that is jointly continuous in `(t, x)`. No differentiability in time is assumed, which
is the regularity of the velocity field of a fluid whose values depend continuously on time in a
space of `C¹` fields.

Write `X(t, s, x)` for `ODE.nonautonomousSolution v _ _ s x t`, the value at time `t` of the
solution of `y' = v_t(y)` which equals `x` at time `s`. This file proves that `X` is `C¹` jointly
in its two times and its initial point. Its derivative in `x` is the propagator of the equation
`ξ' = Dv_τ(X(τ, s, x)) ξ` linearized along the solution, and its derivatives in the two times are
`∂ₜX(t, s, x) = v_t(X(t, s, x))` and `∂ₛX(t, s, x) = -DₓX(t, s, x) v_s(x)`.

## Main results

* `ODE.hasFDerivAt_nonautonomousSolution`: `DₓX(t, s, x)` is the propagator of the linearized
  equation.
* `ODE.hasDerivAt_fderiv_nonautonomousSolution`: the variational equation
  `∂ₜDₓX(t, s, x) = Dv_t(X(t, s, x)) ∘ DₓX(t, s, x)`.
* `ODE.continuous_fderiv_nonautonomousSolution`: `DₓX` is jointly continuous in `(s, x, t)`.
* `ODE.hasDerivAt_nonautonomousSolution_initialTime`: the derivative in the initial time.
* `ODE.contDiff_one_nonautonomousSolution`: `X` is jointly `C¹`.

## References

* P. Hartman, *Ordinary Differential Equations*, 2nd ed., Chapter V, Theorem 3.1.
-/

public section

open Asymptotics Filter MeasureTheory Set TauCeti Topology
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K : ℝ≥0} (hvc : ∀ x, Continuous (v · x)) (hv : ∀ t, LipschitzWith K (v t))
  (hd : ∀ t, Differentiable ℝ (v t)) (hdc : Continuous fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2)

omit [CompleteSpace E] in
include hd hdc in
/-- Along a continuous curve `γ`, the first-order Taylor expansion of `v τ` at `γ τ` is uniform
for `τ` in a compact set. -/
private theorem exists_forall_norm_taylor_le {γ : ℝ → E} (hγ : Continuous γ) {S : Set ℝ}
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ τ ∈ S,
      ‖v τ (γ τ + h) - v τ (γ τ) - fderiv ℝ (v τ) (γ τ) h‖ ≤ ε * ‖h‖ := by
  have hev : ∀ᶠ h in 𝓝 (0 : E), ∀ τ ∈ S,
      ‖fderiv ℝ (v τ) (γ τ + h) - fderiv ℝ (v τ) (γ τ)‖ < ε := by
    refine hS.eventually_forall_of_forall_eventually fun τ _ ↦ ?_
    have hc : Continuous fun q : E × ℝ ↦
        ‖fderiv ℝ (v q.2) (γ q.2 + q.1) - fderiv ℝ (v q.2) (γ q.2)‖ :=
      ((hdc.comp (f := fun q : E × ℝ ↦ (q.2, γ q.2 + q.1)) (by fun_prop)).sub
        (hdc.comp (f := fun q : E × ℝ ↦ (q.2, γ q.2)) (by fun_prop))).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun h hh τ hτ ↦ ?_⟩
  have hmem : h ∈ Metric.ball (0 : E) δ := mem_ball_zero_iff.2 hh
  have key := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z ↦ v τ (γ τ + z)) (φ := fderiv ℝ (v τ) (γ τ))
    (fun z _ ↦ ((hasFDerivAt_comp_add_left (γ τ)).2
      (hd τ (γ τ + z)).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ (hball z hz τ hτ).le) (Metric.mem_ball_self hδ) hmem
  simpa using key

include hd hdc in
/-- **Differentiability in the initial point.** The derivative of the solution of `y' = v_t(y)` at
time `t` in its value `x` at time `s` is the propagator from `s` to `t` of the equation
`ξ' = Dv_τ(y τ) ξ` linearized along the solution `y` through `x`. -/
theorem hasFDerivAt_nonautonomousSolution (s : ℝ) (x : E) (t : ℝ) :
    HasFDerivAt (fun y ↦ nonautonomousSolution v hvc hv s y t)
      (propagator (fun τ ↦ fderiv ℝ (v τ) (nonautonomousSolution v hvc hv s x τ)) t s) x := by
  set γ := nonautonomousSolution v hvc hv s x
  have hγ : Continuous γ := continuous_nonautonomousSolution_apply v hvc hv s x
  set A : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (v τ) (γ τ)
  have hA : Continuous A := hdc.comp (continuous_id.prodMk hγ)
  have hN (τ : ℝ) := hasDerivAt_propagator_left hA s τ
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := uIcc s t)
    (f := fun τ ↦ propagator A τ s) fun τ _ ↦ (hN τ).continuousAt.continuousWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s left_mem_uIcc)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  set B := C * |t - s| * Real.exp (K * |t - s|) + 1
  have hB : 0 < B := by positivity
  obtain ⟨δ, hδ, hT⟩ := exists_forall_norm_taylor_le hd hdc hγ (S := uIcc s t) isCompact_uIcc
    (div_pos hc hB)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hδ (by positivity : 0 < C + 1))] with h hh
  rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hh
  -- Compare the solution through `x + h` with the linear approximation `γ + N h`.
  have hNh (τ : ℝ) (hτ : τ ∈ uIcc s t) : ‖propagator A τ s h‖ ≤ C * ‖h‖ :=
    (propagator A τ s).le_of_opNorm_le (hC τ hτ) h
  have key := norm_le_gronwallBound_of_norm_derivWithin_le (K := K) (δ := 0)
    (ε := c / B * (C * ‖h‖)) (t₀ := s) (a := min s t) (b := max s t)
    (f := fun τ ↦ nonautonomousSolution v hvc hv s (x + h) τ - (γ τ + propagator A τ s h))
    ⟨min_le_left s t, le_max_left s t⟩
    (fun τ _ ↦ ((hasDerivAt_nonautonomousSolution v hvc hv s (x + h) τ).sub
      ((hasDerivAt_nonautonomousSolution v hvc hv s x τ).add
        ((hN τ).clm_apply (hasDerivAt_const τ h)))).hasDerivWithinAt)
    (by simp [γ]) (fun τ hτ ↦ ?_) t ⟨min_le_right s t, le_max_right s t⟩
  · rw [← sub_sub] at key
    refine key.trans ((gronwallBound_zero_le_mul_exp K.coe_nonneg (by positivity)).trans ?_)
    calc c / B * (C * ‖h‖) * |t - s| * Real.exp (K * |t - s|)
        = c / B * (C * |t - s| * Real.exp (K * |t - s|)) * ‖h‖ := by ring
      _ ≤ c / B * B * ‖h‖ := by gcongr; exact (lt_add_one _).le
      _ = c * ‖h‖ := by rw [div_mul_cancel₀ _ hB.ne']
  · have hlt : ‖propagator A τ s h‖ < δ := by
      refine (hNh τ hτ).trans_lt (lt_of_le_of_lt ?_ hh)
      rw [mul_comm]
      gcongr
      exact (lt_add_one C).le
    have hlip := (hv τ).norm_sub_le (nonautonomousSolution v hvc hv s (x + h) τ)
      (γ τ + propagator A τ s h)
    have htay := (hT _ hlt τ hτ).trans
      (mul_le_mul_of_nonneg_left (hNh τ hτ) (div_pos hc hB).le)
    refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) (add_le_add hlip htay)
    congr 1
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero, A]
    abel

include hd hdc in
/-- The derivative in the initial point is the propagator of the linearized equation. -/
theorem fderiv_nonautonomousSolution (s : ℝ) (x : E) (t : ℝ) :
    fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv s y t) x =
      propagator (fun τ ↦ fderiv ℝ (v τ) (nonautonomousSolution v hvc hv s x τ)) t s :=
  (hasFDerivAt_nonautonomousSolution hvc hv hd hdc s x t).fderiv

include hd hdc in
/-- The solution at a fixed time is differentiable in its initial point. -/
theorem differentiable_nonautonomousSolution (s t : ℝ) :
    Differentiable ℝ fun y ↦ nonautonomousSolution v hvc hv s y t :=
  fun x ↦ (hasFDerivAt_nonautonomousSolution hvc hv hd hdc s x t).differentiableAt

include hd hdc in
/-- **The variational equation.** The derivative `DₓX(t, s, x)` of the solution in its initial
point satisfies `∂ₜDₓX(t, s, x) = Dv_t(X(t, s, x)) ∘ DₓX(t, s, x)`. -/
theorem hasDerivAt_fderiv_nonautonomousSolution (s : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv s y τ) x)
      (fderiv ℝ (v t) (nonautonomousSolution v hvc hv s x t) ∘L
        fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv s y t) x) t := by
  simp only [fderiv_nonautonomousSolution hvc hv hd hdc]
  exact hasDerivAt_propagator_left
    (hdc.comp (continuous_id.prodMk (continuous_nonautonomousSolution_apply v hvc hv s x))) s t

include hd hdc in
/-- The derivative of the solution in its initial point is jointly continuous in the initial time,
the initial point and the final time. -/
theorem continuous_fderiv_nonautonomousSolution :
    Continuous fun p : ℝ × E × ℝ ↦
      fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv p.1 y p.2.2) p.2.1 := by
  simp only [fderiv_nonautonomousSolution hvc hv hd hdc]
  -- The coefficient of the linearized equation, as a function of the time and of `(s, x)`.
  have hP : Continuous fun q : ℝ × ℝ × E ↦
      fderiv ℝ (v q.1) (nonautonomousSolution v hvc hv q.2.1 q.2.2 q.1) :=
    hdc.comp (continuous_fst.prodMk ((continuous_nonautonomousSolution v hvc hv).comp
      (f := fun q : ℝ × ℝ × E ↦ (q.2.1, q.2.2, q.1)) (by fun_prop)))
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x, t⟩
  obtain ⟨R, hs, ht⟩ : ∃ R, |s| < R ∧ |t| < R :=
    ⟨max |s| |t| + 1, (le_max_left _ _).trans_lt (lt_add_one _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hcont := continuousOn_propagator_parameter (a := -R) (b := R) (U := univ)
    (P := fun τ (z : ℝ × E) ↦ fderiv ℝ (v τ) (nonautonomousSolution v hvc hv z.1 z.2 τ))
    (fun z _ ↦ (hP.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (.of_forall fun τ _ ↦ (hP.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun _ _ _ ↦ ⟨fun _ ↦ K, continuousOn_const.integrableOn_Icc,
      fun z _ ↦ .of_forall fun τ _ ↦ norm_fderiv_le_of_lipschitz ℝ (hv τ)⟩)
  have hmem : (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (univ : Set (ℝ × E)) ∈ 𝓝 ((t, s), (s, x)) :=
    prod_mem_nhds (prod_mem_nhds (Icc_mem_nhds (neg_lt_of_abs_lt ht) (lt_of_abs_lt ht))
      (Icc_mem_nhds (neg_lt_of_abs_lt hs) (lt_of_abs_lt hs))) univ_mem
  exact ContinuousAt.comp (f := fun p : ℝ × E × ℝ ↦ ((p.2.2, p.1), (p.1, p.2.1)))
    (x := (s, x, t)) (hcont.continuousAt hmem) (by fun_prop)

/-- At coinciding times, the derivative of the solution in the initial time is minus the field. -/
private theorem hasDerivAt_nonautonomousSolution_initialTime_self (s : ℝ) (x : E) :
    HasDerivAt (fun r ↦ nonautonomousSolution v hvc hv r x s) (-v s x) s := by
  -- By the mean value inequality, `X(s, r, x) - x + (r - s) v_s(x)` is `o(r - s)`.
  have hcont : Continuous fun q : ℝ × ℝ ↦ v q.2 (nonautonomousSolution v hvc hv q.1 x q.2) :=
    (continuous_prod_of_continuous_lipschitzWith' (Function.uncurry v) K hv hvc).comp
      (continuous_snd.prodMk ((continuous_nonautonomousSolution v hvc hv).comp
        (f := fun q : ℝ × ℝ ↦ (q.1, x, q.2)) (by fun_prop)))
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Metric.continuousAt_iff'.1
    (hcont.continuousAt (x := (s, s))) c hc)
  filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have key := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le'
    (f := nonautonomousSolution v hvc hv r x) (φ := v s x) (C := c)
    (fun τ _ ↦ (hasDerivAt_nonautonomousSolution v hvc hv r x τ).hasDerivWithinAt)
    (fun τ hτ ↦ ?_) hs hr
  · rw [nonautonomousSolution_self] at key ⊢
    rw [← norm_neg]
    convert key using 2
    simp only [smul_neg]
    abel
  · have := hball (r, τ) (by
      rw [← ball_prod_same]
      exact ⟨hr, hτ⟩)
    simpa [dist_eq_norm] using this.le

include hd hdc in
/-- **The derivative in the initial time**: `∂ₛX(t, s, x) = -DₓX(t, s, x) v_s(x)`. -/
theorem hasDerivAt_nonautonomousSolution_initialTime (s : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun r ↦ nonautonomousSolution v hvc hv r x t)
      (-fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv s y t) x (v s x)) s := by
  -- `X(t, r, x) = X(t, s, X(s, r, x))` for every `r`.
  have hx : nonautonomousSolution v hvc hv s x s = x := nonautonomousSolution_self v hvc hv s x
  have h := (differentiable_nonautonomousSolution hvc hv hd hdc s t x).hasFDerivAt
    |>.comp_hasDerivAt_of_eq s (hasDerivAt_nonautonomousSolution_initialTime_self hvc hv s x)
      hx.symm
  simpa [Function.comp_def] using h

include hd hdc in
/-- **Joint `C¹` regularity.** The solution of `y' = v_t(y)` is `C¹` jointly in its initial time,
its initial point and its final time, for a field which is only continuous in time. -/
theorem contDiff_one_nonautonomousSolution :
    ContDiff ℝ 1 fun p : ℝ × E × ℝ ↦ nonautonomousSolution v hvc hv p.1 p.2.1 p.2.2 := by
  have hX := continuous_nonautonomousSolution v hvc hv
  have hD := continuous_fderiv_nonautonomousSolution hvc hv hd hdc
  have hV := continuous_prod_of_continuous_lipschitzWith' (Function.uncurry v) K hv hvc
  -- The derivatives in `x`, in `t` and in `s`, as continuous families of operators.
  let Dx (p : ℝ × E × ℝ) : E →L[ℝ] E :=
    fderiv ℝ (fun y ↦ nonautonomousSolution v hvc hv p.1 y p.2.2) p.2.1
  let Dt (p : ℝ × E × ℝ) : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ
    (v p.2.2 (nonautonomousSolution v hvc hv p.1 p.2.1 p.2.2))
  let Ds (p : ℝ × E × ℝ) : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ
    (-Dx p (v p.1 p.2.1))
  have hDt : Continuous Dt := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp
    (hV.comp (continuous_snd.snd.prodMk hX))
  have hDs : Continuous Ds := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp
    (hD.clm_apply (hV.comp (continuous_fst.prodMk continuous_snd.fst))).neg
  have hDxt : Continuous fun p ↦ (Dx p).coprod (Dt p) := by fun_prop
  refine contDiff_one_iff_hasFDerivAt.2 ⟨fun p ↦ (Ds p).coprod ((Dx p).coprod (Dt p)),
    by fun_prop, fun p ↦ ?_⟩
  refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun s q ↦ nonautonomousSolution v hvc hv s q.1 q.2)
    (f₁ := fun s q ↦ Ds (s, q)) (f₂ := fun s q ↦ (Dx (s, q)).coprod (Dt (s, q)))
    (.of_forall fun p ↦ (hasDerivAt_nonautonomousSolution_initialTime hvc hv hd hdc
      p.1 p.2.1 p.2.2).hasFDerivAt)
    (.of_forall fun p ↦ ?_) hDs.continuousAt hDxt.continuousAt).hasFDerivAt
  exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p.2)
    (f := fun y τ ↦ nonautonomousSolution v hvc hv p.1 y τ)
    (f₁ := fun y τ ↦ Dx (p.1, y, τ)) (f₂ := fun y τ ↦ Dt (p.1, y, τ))
    (.of_forall fun q ↦
      (differentiable_nonautonomousSolution hvc hv hd hdc p.1 q.2 q.1).hasFDerivAt)
    (.of_forall fun q ↦ (hasDerivAt_nonautonomousSolution v hvc hv p.1 q.1 q.2).hasFDerivAt)
    (hD.comp (f := fun q : E × ℝ ↦ (p.1, q)) (by fun_prop)).continuousAt
    (hDt.comp (f := fun q : E × ℝ ↦ (p.1, q)) (by fun_prop)).continuousAt).hasFDerivAt

end ODE
