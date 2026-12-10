/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Dynamics.Flow.Interval

/-!
# The explicit Euler method along a flow

A deterministic sampler draws an initial point `x` and integrates a field `w` with the explicit
Euler method on a mesh of `[a, b]`, in place of evaluating the flow `ψ b x` of `w`. This file bounds
the error pointwise in `x` from three numbers describing the field: its Lipschitz constant `K` in
space, a time-Lipschitz constant `Λ` with linear growth,
`‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and a bound `B₀` on `‖w t 0‖`. The error is at most
`gronwallBound 0 K (M x hmax / 2) (b - a)`, where `hmax` bounds the steps and
`M x = (Λ + K²) (exp (K (b - a)) ‖x‖ + B₀ gronwallBound 0 K 1 (b - a)) + Λ + K B₀` is affine in
`‖x‖`, so its square is integrable against any initial law with a finite second moment, which is
what a coupling bound between the laws of the flow and of the Euler sampler needs.

The time-Lipschitz hypothesis is checkable on the field itself, and it allows a growth linear in the
state, as for the linear field `w t x = t x`. It is needed: for `w t x = √t` on `ℝ`, which is
continuous but not Lipschitz in time at `0`, one Euler step of size `b` from `0` errs by
`(2 / 3) b ^ (3 / 2)`, which is not `O(b²)`.

## Main results

* `TauCeti.norm_flow_sub_euler_le`: the explicit Euler error at the final time of a mesh.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w ψ : ℝ → E → E} {a b : ℝ}
  {K Λ : ℝ≥0} {B₀ : ℝ}

/-- **The explicit Euler error along a flow.** Let `w` be `K`-Lipschitz in space and Lipschitz in
time with linear growth on `[a, b]`, `‖w r x - w s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, with
`‖w t 0‖ ≤ B₀` there, and let `ψ` be its flow on `[a, b]`. For a mesh with steps in `[0, hmax]`
ending at `b`, the explicit Euler approximation started at `x` is within
`gronwallBound 0 K (M x hmax / 2) (b - a)` of `ψ b x`, where
`M x = (Λ + K²) (exp (K (b - a)) ‖x‖ + B₀ gronwallBound 0 K 1 (b - a)) + Λ + K B₀`. -/
theorem norm_flow_sub_euler_le (hψ : IsFlowOn w ψ a b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (w t))
    (hΛ : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x, ‖w r x - w s x‖ ≤ Λ * (1 + ‖x‖) * |r - s|)
    (hB : ∀ t ∈ Icc a b, ‖w t 0‖ ≤ B₀) (x : E) {h : ℕ → ℝ} {hmax : ℝ} {N : ℕ}
    (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N = b) :
    ‖ψ b x - oneStepSeq (explicitEuler.increment w) a h x N‖ ≤
      gronwallBound 0 K
        (((Λ + K ^ 2) * (Real.exp (K * (b - a)) * ‖x‖ + B₀ * gronwallBound 0 K 1 (b - a)) +
          Λ + K * B₀) * hmax / 2) (b - a) := by
  have h := explicitEuler_error_le_of_norm_sub_le (hψ.isIntegralCurveOn x) hK hΛ hB x hh hb.le
    le_rfl
  rwa [hψ.initial, sub_self, norm_zero, hb] at h

end TauCeti
