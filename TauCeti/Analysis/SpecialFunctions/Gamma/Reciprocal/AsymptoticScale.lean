/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

/-!
# The asymptotic scale of the shifted reciprocal Gamma functions

By `Γ(s + 1) = s Γ(s)`, the reciprocal `1 / Γ(a + n + 2)` is `1 / (a + n + 1)` times
`1 / Γ(a + n + 1)`, and so the functions `a ↦ 1 / Γ(a + n + 1)`, `n = 0, 1, 2, …`, form an
asymptotic scale as `a → +∞`. Expansions of functions of a large parameter in inverse factorials,
such as that of the regularized incomplete beta function `I_x(a, b)`, use this scale.

## Main results

* `Asymptotics.isAsymptoticScale_inv_Gamma_add_natCast_add_one`: the functions
  `a ↦ 1 / Γ(a + n + 1)` form an asymptotic scale along `atTop`.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

/-- The reciprocals `1 / Γ(a + n + 1)`, `n = 0, 1, 2, …`, form an asymptotic scale as
`a → +∞`. -/
theorem isAsymptoticScale_inv_Gamma_add_natCast_add_one :
    IsAsymptoticScale atTop fun (n : ℕ) (a : ℝ) => (Real.Gamma (a + n + 1))⁻¹ := by
  refine .of_isLittleO fun n => ?_
  have h : Tendsto (fun a : ℝ => (a + n + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  refine (((isLittleO_one_iff ℝ).2 h).mul_isBigO
    (isBigO_refl (fun a : ℝ => (Real.Gamma (a + n + 1))⁻¹) atTop)).congr' ?_ (by simp)
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + n + 1 ≠ 0), mul_inv]

end Asymptotics
