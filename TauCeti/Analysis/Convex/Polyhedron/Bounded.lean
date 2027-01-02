/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Bounded convex polyhedra

A nonempty von Neumann bounded convex polyhedron forces its ambient space to be finite-dimensional.
The common kernel of the defining linear parts lies in the recession cone, which is zero by
boundedness.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousConstVAdd E E] [T2Space E] {s : Set E}

/-- A real Hausdorff module with continuous translations that contains a nonempty von Neumann
bounded convex polyhedron is finite-dimensional. -/
theorem IsConvexPolyhedron.finiteDimensional_of_isVonNBounded (hs : IsConvexPolyhedron s)
    (hne : s.Nonempty) (hb : Bornology.IsVonNBounded ℝ s) : FiniteDimensional ℝ E := by
  obtain ⟨n, g, hg⟩ := isConvexPolyhedron_iff.mp hs
  let f (i : Fin n) : E →ᵃ[ℝ] ℝ := (g i).toAffineMap
  have hf : s = {x | ∀ i, f i x ≤ 0} := by
    simpa only [f, ContinuousAffineMap.coe_toAffineMap] using hg
  let L : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (f i).linear
  refine FiniteDimensional.of_injective L ?_
  rw [injective_iff_map_eq_zero L]
  intro v hv
  apply (Submodule.eq_bot_iff _).mp (hb.recessionCone_eq_bot hne)
  rw [hf]
  refine (mem_recessionCone_setOf_forall_iff (hf ▸ hne)).mpr fun i => ?_
  simpa only [L, LinearMap.pi_apply, Pi.zero_apply] using (congrFun hv i).le

end TauCeti
