/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.Normed.Order.ContinuousMap.Basic
public import TauCeti.Analysis.Normed.Order.Lattice.Basic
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

When `X` is compact, positivity also controls the size of `T`, with no continuity assumed. From
`|f| ≤ ‖f‖ • 1` one gets `‖T f‖ ≤ ‖T 1‖ ‖f‖`, so that `T` is continuous and its operator norm is
`‖T 1‖`. This holds for positive linear maps from `C(X, ℝ)` into any normed lattice, such as
`C(Y, ℝ)` for `Y` compact.

## Main results

* `PositiveLinearMap.abs_apply_le_add_mul`: a pointwise bound `|h| ≤ ε + C p` passes through a
  positive linear map `T` as `|T h| ≤ ε T 1 + C T p`.
* `PositiveLinearMap.norm_apply_le`: `‖T f‖ ≤ ‖T 1‖ ‖f‖` for a positive linear map `T` from
  `C(X, ℝ)`, `X` compact, into a normed lattice.
* `PositiveLinearMap.instContinuousLinearMapClassContinuousMap`: positive linear maps from
  `C(X, ℝ)` into a normed lattice are continuous.

By the continuity instance, a positive linear map `T` from `C(X, ℝ)` into a normed lattice gives the
continuous linear map `(PositiveContinuousLinearMap.ofClass T).toContinuousLinearMap`. Its operator
norm is `‖T 1‖` by
`ContinuousLinearMap.opNorm_eq_norm_apply_one_of_monotone _ (OrderHomClass.mono T)`.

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

section Bounded

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [NormedSpace ℝ F]

/-- **Positive linear maps are bounded.** A positive linear map `T` from the continuous functions on
a compact space into a normed lattice satisfies `‖T f‖ ≤ ‖T 1‖ ‖f‖`. -/
theorem norm_apply_le (T : C(X, ℝ) →ₚ[ℝ] F) (f : C(X, ℝ)) : ‖T f‖ ≤ ‖T 1‖ * ‖f‖ :=
  TauCeti.norm_apply_le_of_monotone_of_forall_le_norm_smul T (OrderHomClass.mono T)
    ContinuousMap.le_norm_smul_one f

/-- Positive linear maps from the continuous functions on a compact space into a normed lattice are
continuous. This is the counterpart for `C(X, ℝ)` of Mathlib's instance for positive linear maps
between C⋆-algebras (`Mathlib/Analysis/CStarAlgebra/PositiveLinearMap.lean`), whose design it
follows. -/
instance instContinuousLinearMapClassContinuousMap {G : Type*} [FunLike G C(X, ℝ) F]
    [LinearMapClass G ℝ C(X, ℝ) F] [OrderHomClass G C(X, ℝ) F] :
    ContinuousLinearMapClass G ℝ C(X, ℝ) F where
  map_continuous T :=
    AddMonoidHomClass.continuous_of_bound T _ (norm_apply_le (.ofClass T))

end Bounded

end PositiveLinearMap
