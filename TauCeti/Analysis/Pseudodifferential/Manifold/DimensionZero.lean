/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic

/-!
# Properly supported operators on a discrete manifold

A manifold `M` modelled on `ℝ⁰` is discrete. Every function on it is smooth, and by
`TauCeti.mem_classicalPseudodifferentialOperators_of_dim_eq_zero` every properly supported operator
on `C^∞(M, ℂ)` is a classical pseudodifferential operator of every order. This file describes these
operators as matrices: `TauCeti.IsProperlySupported.exists_forall_apply_eq_sum_of_discreteTopology`
writes the value `P u x` as a finite linear combination `∑ a(y) u(y)` of values of `u`, with points
`y` and coefficients `a(y)` that do not depend on `u`. The manifold need not be compact: proper
support makes the rows of the matrix finite. The value `P v x` depends continuously on parameters
in `v` and `x` (`TauCeti.IsProperlySupported.continuous_apply_of_discreteTopology`).

Such a matrix replaces the chart symbols in dimension `0`, where a chart contains only one point and
does not see how `P` connects two points.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **On a discrete manifold, a properly supported operator is a matrix with finite rows.** For a
properly supported operator `P` and a point `x` there are finitely many points `y` and coefficients
`a y`, independent of `u`, with `P u x = ∑ a(y) u(y)` for every smooth function `u`. -/
theorem IsProperlySupported.exists_forall_apply_eq_sum_of_discreteTopology [DiscreteTopology M]
    (hP : IsProperlySupported P) (x : M) :
    ∃ (s : Finset M) (a : M → ℂ), ∀ u, P u x = ∑ y ∈ s, a y * u y := by
  classical
  -- `P u x` only depends on `u` on a compact set `K`, which is finite.
  obtain ⟨K, hK, hPK⟩ := hP.exists_isCompact_forall_eqOn (isCompact_singleton (x := x))
  let δ (y : M) : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun z ↦ if z = y then 1 else 0, contMDiff_of_discreteTopology⟩
  have hδ (y z : M) : δ y z = if z = y then 1 else 0 :=
    congrFun (ContMDiffMap.coeFn_mk _ contMDiff_of_discreteTopology) z
  -- The coefficient `a y` is the value at `x` of `P` on the indicator function of `y`.
  refine ⟨hK.finite_of_discrete.toFinset, fun y ↦ P (δ y) x, fun u ↦ ?_⟩
  have h := hPK u (∑ y ∈ hK.finite_of_discrete.toFinset, u y • δ y)
    (fun z hz ↦ by simp [hδ, hz]) rfl
  simp [h, mul_comm]

/-- **Continuity in parameters on a discrete manifold.**
If the functions `v t` depend on `t` so that every value `v t y` is continuous in `t`, and the
point `x t` depends continuously on `t`, then so does `P (v t) (x t)`, for a properly supported
operator `P`. No continuity of `P` is assumed. -/
theorem IsProperlySupported.continuous_apply_of_discreteTopology [DiscreteTopology M]
    (hP : IsProperlySupported P) {T : Type*} [TopologicalSpace T]
    {v : T → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hv : ∀ y, Continuous fun t ↦ v t y)
    {x : T → M} (hx : Continuous x) : Continuous fun t ↦ P (v t) (x t) := by
  -- Near `t₀` the point `x t` is constant, and there `P` is a finite linear combination of values.
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  obtain ⟨s, a, ha⟩ := hP.exists_forall_apply_eq_sum_of_discreteTopology (x t₀)
  refine (continuous_finsetSum s fun y _ ↦
    continuous_const.mul (hv y)).continuousAt.congr (f := fun t ↦ ∑ y ∈ s, a y * v t y) ?_
  filter_upwards [hx.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {x t₀}).mem_nhds rfl)] with t (ht : x t = x t₀)
  rw [ht, ha]

end TauCeti
