/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Dynamics.Flow.Interval

/-!
# Heun's method along a flow

Let `ψ` be a flow on `[0, b]` of a field `w` that is `K`-Lipschitz in space. Suppose that the map
`r ↦ w r (ψ r x)` is `M₂`-Lipschitz on `[0, b]` and has an `M₃`-Lipschitz derivative there.
Heun's method from `x` on a mesh of `[0, b]` with steps in `[0, hmax]` then errs at time `b` by at
most `gronwallBound 0 (K (1 + hmax K / 2)) ((M₃ / 12 + K M₂ / 4) hmax²) b`. This is the global
error bound `TauCeti.ButcherTableau.heun_error_le` along the integral curve `ψ · x`.

## Main results

* `TauCeti.norm_flow_sub_heun_le`: the error of Heun's method along one trajectory of a flow.

## References

* J. Benton, G. Deligiannidis and A. Doucet, *Error bounds for flow matching methods*,
  Transactions on Machine Learning Research, 2024, arXiv:2305.16860 (version 2).
-/

public section

open Set
open scoped NNReal

namespace TauCeti

open ButcherTableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The error of Heun's method along a flow.** Let `ψ` be a flow of `w` on `[0, b]`, let `w` be
`K`-Lipschitz in space, and let `r ↦ w r (ψ r x)` be `M₂`-Lipschitz on `[0, b]` with an
`M₃`-Lipschitz derivative `y₂` within `[0, b]`. On a mesh from `0` with steps in `[0, hmax]` and
last node `b`, Heun's method from `x` satisfies
`‖ψ b x - Y N‖ ≤ gronwallBound 0 (K (1 + hmax K / 2)) ((M₃ / 12 + K M₂ / 4) hmax²) b`. -/
theorem norm_flow_sub_heun_le {w ψ : ℝ → E → E} {K M₂ M₃ : ℝ≥0} {b hmax : ℝ}
    (hK : ∀ t, LipschitzWith K (w t)) (hψ : IsFlowOn w ψ 0 b) {x : E} {y₂ : ℝ → E}
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ w r (ψ r x)) (Icc 0 b))
    (hy₂ : ∀ r ∈ Icc 0 b, HasDerivWithinAt (fun r ↦ w r (ψ r x)) (y₂ r) (Icc 0 b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc 0 b)) {h : ℕ → ℝ} {N : ℕ}
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hN : meshNode 0 h N = b) :
    ‖ψ b x - oneStepSeq (heun.increment w) 0 h x N‖ ≤
      gronwallBound 0 (K * (1 + hmax * K / 2)) ((M₃ / 12 + K * M₂ / 4) * hmax ^ 2) b := by
  have h := heun_error_le (hψ.isIntegralCurveOn x) hK hM₂ hy₂ hM₃ x hh hN.le le_rfl
  rwa [hN, hψ.initial, sub_self, norm_zero, sub_zero] at h

end TauCeti
