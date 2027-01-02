/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed

/-!
# Exposed subsets of a set with finite-dimensional span

If a set `P` in a Hausdorff locally convex space spans a finite-dimensional subspace, then every
linear functional bounded above by `c` on `P` exposes the part of `P` where it takes the value `c`
(`Module.Dual.isExposed_setOf_apply_eq_of_finiteDimensional_span`). The functional need not be
continuous: its restriction to the span of `P` is, and extends to a continuous functional by the
Hahn-Banach theorem.
-/

public section

/-- A linear functional bounded above by `c` on a set `P` with finite-dimensional span exposes the
part of `P` where it takes the value `c`. The functional need not be continuous: on `P` it agrees
with a continuous one. -/
theorem Module.Dual.isExposed_setOf_apply_eq_of_finiteDimensional_span {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {P : Set E} [FiniteDimensional ℝ (Submodule.span ℝ P)]
    (l : Module.Dual ℝ E) {c : ℝ} (hl : ∀ x ∈ P, l x ≤ c) : IsExposed ℝ P {x ∈ P | l x = c} := by
  obtain ⟨l', hl'⟩ := StrongDual.exists_extension (Submodule.span ℝ P)
    (l ∘ₗ (Submodule.span ℝ P).subtype).toContinuousLinearMap
  have heq : ∀ x ∈ P, l' x = l x := fun x hx ↦ by
    simpa using hl' ⟨x, Submodule.subset_span hx⟩
  have h := l'.toContinuousAffineMap.isExposed_setOf_eq_of_le (P := P) (c := c) fun x hx ↦ by
    rw [ContinuousLinearMap.coe_toContinuousAffineMap, heq x hx]
    exact hl x hx
  rw [ContinuousLinearMap.coe_toContinuousAffineMap] at h
  convert h using 1
  exact Set.ext fun x ↦ and_congr_right fun hx ↦ by rw [heq x hx]
