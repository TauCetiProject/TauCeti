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
import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Positive linear maps of spaces of continuous functions

Let `T : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)` be a positive linear map. A pointwise bound `|h| ≤ ε + C p` on
`X`, with `p` a continuous function, is an inequality `|h| ≤ ε • 1 + C • p` between continuous
functions. Since `|T h| ≤ T |h|` for the monotone additive map `T`, linearity and monotonicity of
`T` turn it into the bound `|T h| ≤ ε T 1 + C T p` on `Y`. This is the step by which positivity
enters the proofs of Korovkin's theorem and of its quantitative form (DeVore–Lorentz, Chapter 1,
§3).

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
  have hle : |h| ≤ ε • 1 + C • p := ContinuousMap.le_def.2 fun x ↦ by simpa using hh x
  have := ContinuousMap.le_def.1
    ((TauCeti.abs_apply_le_apply_abs T (OrderHomClass.mono T) h).trans (OrderHomClass.mono T hle)) y
  simpa only [map_add, map_smul, ContinuousMap.abs_apply, add_apply, smul_apply, smul_eq_mul]
    using this

end PositiveLinearMap
