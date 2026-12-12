/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.ODE.Regularity

/-!
# The explicit Euler method along a flow: the error from regularity of the field

Let `w : ℝ → E → E` be a field that is `K`-Lipschitz in the state for `t ∈ [0, b]`, Lipschitz in
time with a constant growing linearly in the state,
`‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|` for `r, s ∈ [0, b]`, and bounded at the origin,
`‖w t 0‖ ≤ B₀` on `[0, b]`, and let `ψ` be a flow of `w` on `[0, b]`. The explicit Euler method
started at `x` on a mesh of `[0, b]` with steps at most `hmax` errs at time `b` by at most
`gronwallBound 0 K (M x * hmax / 2) b`, where
`M x = (Λ + K²) (exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b) + Λ + K B₀`.

The hypotheses are checkable on the field. Grönwall's inequality
(`IsIntegralCurveOn.norm_le_of_norm_le`) bounds the trajectory by
`P = exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b`, so the speed is at most `K P + B₀` and
`r ↦ w r (ψ r x)` is `M x`-Lipschitz on `[0, b]` (`IsIntegralCurveOn.lipschitzOnWith_velocity`);
then the error bound of the explicit Euler method in terms of that Lipschitz constant,
`TauCeti.explicitEuler_error_le`, applies.

## Main results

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

/-- **The Euler error from regularity of the field.** Along a flow `ψ` on `[0, b]` of a field `w`
that is `K`-Lipschitz in space for `t ∈ [0, b]`, Lipschitz in time with linear growth,
`‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and bounded by `B₀` at the origin, the explicit Euler
method started at `x` on a mesh of `[0, b]` with steps in `[0, hmax]` errs at time `b` by at most
`gronwallBound 0 K (M x * hmax / 2) b`, with
`M x = (Λ + K²) (exp (K b) ‖x‖ + B₀ · gronwallBound 0 K 1 b) + Λ + K B₀`. -/
theorem norm_flow_sub_euler_le {w ψ : ℝ → E → E} {K Λ : ℝ≥0} {b B₀ hmax : ℝ}
    (hK : ∀ t ∈ Icc 0 b, LipschitzWith K (w t))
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
    have h1 := (hK t ht).norm_sub_le z 0
    rw [sub_zero] at h1
    linarith [norm_sub_norm_le (w t z) (w t 0), hB₀ t ht]
  set P := exp (K * b) * ‖x‖ + B₀ * gronwallBound 0 K 1 b
  have hP : ∀ r ∈ Icc 0 b, ‖ψ r x‖ ≤ P := fun r hr => by
    refine (hy.norm_le_of_norm_le hw ⟨le_rfl, hb⟩ hr).trans ?_
    rw [hψ.initial, sub_zero, abs_of_nonneg hr.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.2
      (mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (gronwallBound_mono le_rfl zero_le_one K.coe_nonneg hr.2) hB₀0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 ⟨le_rfl, hb⟩)
  -- The velocity `r ↦ w r (ψ r x)` is Lipschitz: the field is `Λ (1 + P)`-Lipschitz in time
  -- along the trajectory, `K`-Lipschitz in space, and the speed is at most `K P + B₀`.
  have hM := hy.lipschitzOnWith_velocity (convex_Icc 0 b) (K := (Λ * (1 + P)).toNNReal)
    (L := K) (B := (K * P + B₀).toNNReal)
    (by
      rintro _ ⟨r, hr, rfl⟩
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      exact (hΛ s hs t ht _).trans (by gcongr; exact hP r hr))
    (fun t ht => (hK t ht).lipschitzOnWith)
    (fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
      exact (hw t ht _).trans (by gcongr; exact hP t ht))
  have hMeq : (((Λ * (1 + P)).toNNReal + K * (K * P + B₀).toNNReal : ℝ≥0) : ℝ) =
      (Λ + K ^ 2) * P + Λ + K * B₀ := by
    rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  have h := explicitEuler_error_le hy hM hK x hh hN.le le_rfl
  rwa [hN, hψ.initial, sub_self, norm_zero, sub_zero, hMeq] at h

end TauCeti
