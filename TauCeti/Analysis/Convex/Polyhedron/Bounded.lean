/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Bounded convex polyhedra

A nonempty von Neumann bounded convex polyhedron forces its ambient space to be finite-dimensional.
The common kernel of the defining linear parts lies in the recession cone, which is zero by
boundedness.

In a real normed space the same argument applies to a polyhedron `TauCeti.polyhedron f c` given by
linear functionals `f j` that need not be continuous. If it is bounded and nonempty, it contains no
half-line, so no nonzero direction is nonnegative on all the functionals; with finitely many
constraints this forces the ambient space to be finite-dimensional.

## Main results

* `TauCeti.IsConvexPolyhedron.finiteDimensional_of_isVonNBounded`: a real Hausdorff module with
  continuous translations that contains a nonempty von Neumann bounded convex polyhedron is
  finite-dimensional.
* `TauCeti.eq_zero_of_isBounded_polyhedron`: a direction on which every constraint functional of
  a nonempty bounded polyhedron is nonnegative vanishes.
* `TauCeti.finiteDimensional_of_isBounded_polyhedron`: a nonempty bounded polyhedron with finitely
  many constraints lives in a finite-dimensional space.
-/

public section

open Set

namespace TauCeti

section IsConvexPolyhedron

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

end IsConvexPolyhedron

section Polyhedron

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → Module.Dual ℝ E} {c : ι → ℝ}

/-- **A bounded polyhedron contains no half-line.** A direction on which every constraint
functional is nonnegative vanishes, as soon as the polyhedron is bounded and nonempty. -/
theorem eq_zero_of_isBounded_polyhedron (hb : Bornology.IsBounded (polyhedron f c)) {x : E}
    (hx : x ∈ polyhedron f c) {d : E} (hd : ∀ j, 0 ≤ f j d) : d = 0 := by
  have hrec : d ∈ Set.recessionCone ℝ (polyhedron f c) :=
    Set.mem_recessionCone.2 fun y hy t ht ↦ mem_polyhedron.2 fun j ↦ by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mem_polyhedron.1 hy j, mul_nonneg ht (hd j)]
  rwa [(NormedSpace.isVonNBounded_of_isBounded ℝ hb).recessionCone_eq_bot ⟨x, hx⟩,
    Submodule.mem_bot] at hrec

/-- A nonempty bounded polyhedron cut out by finitely many constraints lives in a
finite-dimensional space. -/
theorem finiteDimensional_of_isBounded_polyhedron [Finite ι]
    (hb : Bornology.IsBounded (polyhedron f c)) (hne : (polyhedron f c).Nonempty) :
    FiniteDimensional ℝ E := by
  obtain ⟨x, hx⟩ := hne
  -- A vector on which every functional vanishes is zero, so `E` embeds into `ℝ^ι`.
  have hinj : Function.Injective (LinearMap.pi f) :=
    LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun d hd ↦
      eq_zero_of_isBounded_polyhedron hb hx fun j ↦ by
        have h := congrFun (LinearMap.mem_ker.1 hd) j
        rw [LinearMap.pi_apply] at h
        exact h.ge
  exact FiniteDimensional.of_injective _ hinj

end Polyhedron

end TauCeti
