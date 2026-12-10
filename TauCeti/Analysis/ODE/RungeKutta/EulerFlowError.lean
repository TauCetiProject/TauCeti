/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# The explicit Euler method along a flow: the error from regularity of the field

Let `w : ℝ → E → E` be a field that is `K`-Lipschitz in the state, Lipschitz in time with a
constant growing linearly in the state,
`‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|` for `r, s ∈ [0, b]`, and bounded at the origin,
`‖w t 0‖ ≤ B₀` on `[0, b]`, and let `ψ` be a flow of `w` on `[0, b]`. The explicit Euler method
started at `x` on a mesh of `[0, b]` with steps at most `hmax` errs at time `b` by at most
`gronwallBound 0 K (M x * hmax / 2) b`, where
`M x = (Λ + K²) (exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b) + Λ + K B₀`.

The hypotheses are checkable on the field. Grönwall's inequality bounds the trajectory by
`P = exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b`, so the trajectory is `(B₀ + K P)`-Lipschitz and
`r ↦ w r (ψ r x)` is `M x`-Lipschitz on `[0, b]`; then the error bound of the explicit Euler
method in terms of that Lipschitz constant, `TauCeti.explicitEuler_error_le`, applies.

## Main results

* `TauCeti.norm_le_of_isIntegralCurveOn_of_norm_le`: the a priori bound
  `‖y t‖ ≤ exp (K t) ‖y 0‖ + B₀ · gronwallBound 0 K 1 t` on an integral curve of a field with
  `‖w t z‖ ≤ K ‖z‖ + B₀`.
* `TauCeti.norm_flow_sub_euler_le`: the Euler error bound along the flow.

## References

* J. Benton, G. Deligiannidis and A. Doucet, *Error bounds for flow matching methods*,
  Transactions on Machine Learning Research, 2024, arXiv:2305.16860.
-/

public section

open Set Real
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A priori bound on an integral curve.** If `‖w t z‖ ≤ K ‖z‖ + B₀` for `t ∈ [0, b]` and every
`z`, an integral curve `y` of `w` on `[0, b]` satisfies
`‖y t‖ ≤ exp (K t) ‖y 0‖ + B₀ · gronwallBound 0 K 1 t` there. -/
theorem norm_le_of_isIntegralCurveOn_of_norm_le {w : ℝ → E → E} {y : ℝ → E} {K B₀ b : ℝ}
    (hy : IsIntegralCurveOn y w (Icc 0 b)) (hw : ∀ t ∈ Icc 0 b, ∀ z, ‖w t z‖ ≤ K * ‖z‖ + B₀)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖y t‖ ≤ exp (K * t) * ‖y 0‖ + B₀ * gronwallBound 0 K 1 t := by
  have h := norm_le_gronwallBound_of_norm_derivWithin_le ⟨le_rfl, ht.1.trans ht.2⟩ hy le_rfl
    (fun s hs => hw s hs _) t ht
  rwa [sub_zero, abs_of_nonneg ht.1, gronwallBound_eq_mul_exp_add_mul, mul_comm (‖y 0‖)] at h

/-- **The Euler error from regularity of the field.** Along a flow `ψ` on `[0, b]` of a field `w`
that is `K`-Lipschitz in space, Lipschitz in time with linear growth,
`‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and bounded by `B₀` at the origin, the explicit Euler
method started at `x` on a mesh of `[0, b]` with steps in `[0, hmax]` errs at time `b` by at most
`gronwallBound 0 K (M x * hmax / 2) b`, with
`M x = (Λ + K²) (exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b) + Λ + K B₀`. -/
theorem norm_flow_sub_euler_le {w ψ : ℝ → E → E} {K Λ : ℝ≥0} {b B₀ hmax : ℝ}
    (hK : ∀ t, LipschitzWith K (w t))
    (hΛ : ∀ r ∈ Icc 0 b, ∀ s ∈ Icc 0 b, ∀ x, ‖w r x - w s x‖ ≤ Λ * (1 + ‖x‖) * |r - s|)
    (hB₀ : ∀ t ∈ Icc 0 b, ‖w t 0‖ ≤ B₀) (hψ : IsFlowOn w ψ 0 b) {h : ℕ → ℝ} {N : ℕ}
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) (x : E) :
    ‖ψ b x - oneStepSeq (explicitEuler.increment w) 0 h x N‖ ≤
      gronwallBound 0 K
        (((Λ + K ^ 2) * (Real.exp (K * b) * ‖x‖ + B₀ * gronwallBound 0 K 1 b) + Λ + K * B₀) *
          hmax / 2) b := by
  have hy := hψ.isIntegralCurveOn x
  have hb : 0 ≤ b := (meshNode_mem_Icc (fun n hn => (hh n hn).1) hN.le le_rfl).1.trans_eq hN
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0 ⟨le_rfl, hb⟩)
  have hw : ∀ t ∈ Icc 0 b, ∀ z, ‖w t z‖ ≤ K * ‖z‖ + B₀ := fun t ht z => by
    have h1 := (hK t).norm_sub_le z 0
    rw [sub_zero] at h1
    linarith [norm_sub_norm_le (w t z) (w t 0), hB₀ t ht]
  set P := exp (K * b) * ‖x‖ + B₀ * gronwallBound 0 K 1 b
  have hP : ∀ r ∈ Icc 0 b, ‖ψ r x‖ ≤ P := fun r hr => by
    refine (norm_le_of_isIntegralCurveOn_of_norm_le hy hw hr).trans ?_
    rw [hψ.initial]
    exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.2
      (mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (gronwallBound_mono le_rfl zero_le_one K.coe_nonneg hr.2) hB₀0)
  have hlip : ∀ r ∈ Icc 0 b, ∀ s ∈ Icc 0 b, ‖ψ r x - ψ s x‖ ≤ (K * P + B₀) * |r - s| :=
    fun r hr s hs => by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy
        (fun t ht => (hw t ht _).trans (by gcongr; exact hP t ht)) (convex_Icc 0 b) hs hr
  set M := ((Λ + K ^ 2) * P + Λ + K * B₀ : ℝ)
  have hM0 : 0 ≤ M := by
    have : 0 ≤ P := (norm_nonneg _).trans (hP 0 ⟨le_rfl, hb⟩)
    positivity
  have hM : LipschitzOnWith M.toNNReal (fun r => w r (ψ r x)) (Icc 0 b) := by
    refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
    rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
    calc ‖w r (ψ r x) - w s (ψ s x)‖
        ≤ ‖w r (ψ r x) - w s (ψ r x)‖ + ‖w s (ψ r x) - w s (ψ s x)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Λ * (1 + P) * ‖r - s‖ + K * ((K * P + B₀) * ‖r - s‖) := by
          rw [Real.norm_eq_abs]
          gcongr
          · exact (hΛ r hr s hs _).trans (by gcongr; exact hP r hr)
          · exact ((hK s).norm_sub_le _ _).trans (by gcongr; exact hlip r hr s hs)
      _ = M * ‖r - s‖ := by ring
  have h := explicitEuler_error_le hy hM (fun t _ => hK t) x hh hN.le le_rfl
  rwa [hN, hψ.initial, sub_self, norm_zero, sub_zero, Real.coe_toNNReal _ hM0] at h

end TauCeti
