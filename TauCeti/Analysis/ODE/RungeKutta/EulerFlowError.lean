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

The same route bounds the error at every node along any integral curve on `[a, b]`, started from
any initial value `y₀`, with the initial error propagated by `gronwallBound ‖y a - y₀‖`.

## Main results

* `TauCeti.explicitEuler_error_le_of_norm_sub_le`: the nodal Euler error bound along an integral
  curve on `[a, b]`.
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

/-- **The explicit Euler error from regularity of the field.** Let `f` be `K`-Lipschitz in space
on `[a, b]`, Lipschitz in time with linear growth, `‖f r x - f s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and
bounded by `B₀` at the origin there. Along an integral curve `y` of `f` on `[a, b]`, the explicit
Euler method started at `y₀` on a mesh in `[a, b]` with steps in `[0, hmax]` errs at every node
`t_n` by at most `gronwallBound ‖y a - y₀‖ K (M * hmax / 2) (t_n - a)`, with
`M = (Λ + K²) (exp (K (b - a)) ‖y a‖ + B₀ · gronwallBound 0 K 1 (b - a)) + Λ + K B₀`. -/
theorem explicitEuler_error_le_of_norm_sub_le {f : ℝ → E → E} {y : ℝ → E} {a b : ℝ}
    {K Λ : ℝ≥0} {B₀ : ℝ} (hy : IsIntegralCurveOn y f (Icc a b))
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hΛ : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x, ‖f r x - f s x‖ ≤ Λ * (1 + ‖x‖) * |r - s|)
    (hB₀ : ∀ t ∈ Icc a b, ‖f t 0‖ ≤ B₀) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ}
    (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (explicitEuler.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ K
        (((Λ + K ^ 2) * (Real.exp (K * (b - a)) * ‖y a‖ + B₀ * gronwallBound 0 K 1 (b - a)) +
          Λ + K * B₀) * hmax / 2) (meshNode a h n - a) := by
  have ha : a ∈ Icc a b := by
    simpa using meshNode_mem_Icc (fun k hk => (hh k hk).1) hb (Nat.zero_le N)
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ a ha)
  have hw : ∀ t ∈ Icc a b, ∀ z, ‖f t z‖ ≤ K * ‖z‖ + B₀ := fun t ht z => by
    have h1 := (hK t ht).norm_sub_le z 0
    rw [sub_zero] at h1
    linarith [norm_sub_norm_le (f t z) (f t 0), hB₀ t ht]
  set P := exp (K * (b - a)) * ‖y a‖ + B₀ * gronwallBound 0 K 1 (b - a)
  have hP : ∀ r ∈ Icc a b, ‖y r‖ ≤ P := fun r hr => by
    have hra : r - a ≤ b - a := sub_le_sub_right hr.2 a
    refine (hy.norm_le_of_norm_le hw ha hr).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hr.1)]
    exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.2
      (mul_le_mul_of_nonneg_left hra K.coe_nonneg)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (gronwallBound_mono le_rfl zero_le_one K.coe_nonneg hra) hB₀0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP a ha)
  -- The velocity `r ↦ f r (y r)` is Lipschitz: the field is `Λ (1 + P)`-Lipschitz in time
  -- along the trajectory, `K`-Lipschitz in space, and the speed is at most `K P + B₀`.
  have hM := hy.lipschitzOnWith_velocity (convex_Icc a b) (K := (Λ * (1 + P)).toNNReal)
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
  have h := explicitEuler_error_le hy hM hK y₀ hh hb hn
  rwa [hMeq] at h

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
  have h := explicitEuler_error_le_of_norm_sub_le (hψ.isIntegralCurveOn x) hK hΛ hB₀ x hh hN.le
    le_rfl
  rwa [hN, hψ.initial, sub_self, norm_zero, sub_zero] at h

end TauCeti
