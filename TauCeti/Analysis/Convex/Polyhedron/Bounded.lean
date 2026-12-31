/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Bounded polyhedra in real normed spaces

A nonempty bounded polyhedron `TauCeti.polyhedron f c` contains no half-line, so no nonzero
direction is nonnegative on all the constraint functionals. With finitely many constraints this
forces the ambient space to be finite-dimensional.

## Main results

* `TauCeti.eq_zero_of_isBounded_polyhedron`: a direction on which every constraint functional of
  a nonempty bounded polyhedron is nonnegative vanishes.
* `TauCeti.finiteDimensional_of_isBounded_polyhedron`: a nonempty bounded polyhedron with finitely
  many constraints lives in a finite-dimensional space.
-/

public section

namespace TauCeti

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

end TauCeti
