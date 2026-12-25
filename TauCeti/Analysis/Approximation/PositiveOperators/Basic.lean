/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Positive linear maps of spaces of continuous functions

Let `T : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)` be a positive linear map. A pointwise bound `|h| ≤ ε + C p` on
`X`, with `p` a continuous function, is an inequality `-(ε • 1 + C • p) ≤ h ≤ ε • 1 + C • p`
between continuous functions, so linearity and monotonicity of `T` turn it into the bound
`|T h| ≤ ε T 1 + C T p` on `Y`. This is the step by which positivity enters the proofs of
Korovkin's theorem and of its quantitative form (DeVore–Lorentz, Chapter 1, §3).

## Main results

* `PositiveLinearMap.abs_apply_le_add_mul`: a pointwise bound `|h| ≤ ε + C p` passes through a
  positive linear map `T` as `|T h| ≤ ε T 1 + C T p`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 1, §3, pp. 8–10.
-/

public section

namespace PositiveLinearMap

/-- A pointwise bound `|h| ≤ ε + C p` passes through a positive linear map `T`:
`|T h| ≤ ε T 1 + C T p`. -/
theorem abs_apply_le_add_mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) {h p : C(X, ℝ)} {ε C : ℝ}
    (hh : ∀ x, |h x| ≤ ε + C * p x) (y : Y) : |T h y| ≤ ε * T 1 y + C * T p y := by
  have hT : T (ε • 1 + C • p) = ε • T 1 + C • T p := by rw [map_add, map_smul, map_smul]
  have hle : h ≤ ε • 1 + C • p := ContinuousMap.le_def.2 fun x ↦ by
    simpa using (le_abs_self _).trans (hh x)
  have hge : -(ε • 1 + C • p) ≤ h := ContinuousMap.le_def.2 fun x ↦ by
    have := (neg_abs_le (h x)).trans' (neg_le_neg (hh x))
    simp only [neg_apply, add_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
    linarith
  have h₁ := ContinuousMap.le_def.1 (OrderHomClass.mono T hle) y
  have h₂ := ContinuousMap.le_def.1 (OrderHomClass.mono T hge) y
  rw [hT] at h₁
  rw [map_neg, hT] at h₂
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

end PositiveLinearMap
