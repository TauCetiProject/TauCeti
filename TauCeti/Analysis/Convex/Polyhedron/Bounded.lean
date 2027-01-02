/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Bounded convex polyhedra

Let `E` be a real Hausdorff module with continuous translations, and let `TauCeti.polyhedron f c` be
the polyhedron in `E` cut out by the constraints `c j ≤ f j x`, where the linear functionals `f j`
need not be continuous. If it is nonempty and von Neumann bounded, its recession cone is zero, so it
contains no half-line: a direction on which all the functionals are nonnegative vanishes. With
finitely many constraints, the functionals then embed `E` into a finite power of `ℝ`, so `E` is
finite-dimensional.

In particular, a nonempty von Neumann bounded convex polyhedron (`TauCeti.IsConvexPolyhedron`, cut
out by finitely many continuous affine inequalities) forces its ambient space to be
finite-dimensional.

## Main results

* `TauCeti.eq_zero_of_isVonNBounded_polyhedron`: a direction on which every constraint functional of
  a nonempty von Neumann bounded polyhedron is nonnegative vanishes.
* `TauCeti.finiteDimensional_of_isVonNBounded_polyhedron`: a real Hausdorff module with continuous
  translations that contains a nonempty von Neumann bounded polyhedron with finitely many
  constraints is finite-dimensional.
* `TauCeti.IsConvexPolyhedron.finiteDimensional_of_isVonNBounded`: the same for a convex polyhedron
  in the sense of `TauCeti.IsConvexPolyhedron`.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousConstVAdd E E] [T2Space E]

section Polyhedron

variable {ι : Type*} {f : ι → Module.Dual ℝ E} {c : ι → ℝ}

/-- **A von Neumann bounded polyhedron contains no half-line.** In a real Hausdorff module with
continuous translations, a direction on which every constraint functional is nonnegative vanishes,
as soon as the polyhedron is von Neumann bounded and nonempty. The functionals need not be
continuous. -/
theorem eq_zero_of_isVonNBounded_polyhedron (hb : Bornology.IsVonNBounded ℝ (polyhedron f c))
    {x : E} (hx : x ∈ polyhedron f c) {d : E} (hd : ∀ j, 0 ≤ f j d) : d = 0 := by
  have hrec : d ∈ Set.recessionCone ℝ (polyhedron f c) :=
    Set.mem_recessionCone.2 fun y hy t ht ↦ mem_polyhedron.2 fun j ↦ by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mem_polyhedron.1 hy j, mul_nonneg ht (hd j)]
  rwa [hb.recessionCone_eq_bot ⟨x, hx⟩, Submodule.mem_bot] at hrec

/-- A real Hausdorff module with continuous translations that contains a nonempty von Neumann
bounded polyhedron cut out by finitely many constraints is finite-dimensional. The constraint
functionals need not be continuous. -/
theorem finiteDimensional_of_isVonNBounded_polyhedron [Finite ι]
    (hb : Bornology.IsVonNBounded ℝ (polyhedron f c)) (hne : (polyhedron f c).Nonempty) :
    FiniteDimensional ℝ E := by
  obtain ⟨x, hx⟩ := hne
  -- A vector on which every functional vanishes is zero, so `E` embeds into `ℝ^ι`.
  have hinj : Function.Injective (LinearMap.pi f) :=
    LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun d hd ↦
      eq_zero_of_isVonNBounded_polyhedron hb hx fun j ↦ by
        have h := congrFun (LinearMap.mem_ker.1 hd) j
        rw [LinearMap.pi_apply] at h
        exact h.ge
  exact FiniteDimensional.of_injective _ hinj

end Polyhedron

/-- A real Hausdorff module with continuous translations that contains a nonempty von Neumann
bounded convex polyhedron is finite-dimensional. -/
theorem IsConvexPolyhedron.finiteDimensional_of_isVonNBounded {s : Set E}
    (hs : IsConvexPolyhedron s) (hne : s.Nonempty) (hb : Bornology.IsVonNBounded ℝ s) :
    FiniteDimensional ℝ E := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hs
  have h : {x | ∀ i, g i x ≤ 0} =
      polyhedron (fun i ↦ -(g i).toAffineMap.linear) fun i ↦ g i 0 := by
    ext x
    rw [mem_ofPred_eq, mem_polyhedron]
    refine forall_congr' fun i ↦ ?_
    have hi := congrFun (g i).toAffineMap.decomp x
    simp only [Pi.add_apply, ContinuousAffineMap.coe_toAffineMap] at hi
    rw [hi, LinearMap.neg_apply, le_neg, ← le_neg_iff_add_nonpos_right]
  rw [h] at hne hb
  exact finiteDimensional_of_isVonNBounded_polyhedron hb hne

end TauCeti
