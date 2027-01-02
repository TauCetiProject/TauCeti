/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Projections onto fibers in a direct sum

The projections onto fibers are orthogonal idempotents. They form a complete family
when the set of fibers is finite.
-/

public section

namespace Finsupp

variable (R : Type*) [Semiring R] {X I V : Type*} [AddCommMonoid V] [Module R V] (π : X → I)
  [DecidableEq I]

/-- Retain exactly the coordinates in the fiber of `π` over `i`. -/
noncomputable def fiberProjection (i : I) : Module.End R (X →₀ V) :=
  (supported V R {x | π x = i}).subtype.comp (restrictDom V R {x | π x = i})

/-- The projection is the filter on the fiber. -/
theorem fiberProjection_eq_filter (i : I) (v : X →₀ V) :
    fiberProjection R π i v = v.filter (π · = i) :=
  restrictDom_apply _ v

/-- The coordinate formula for projection onto a fiber. -/
@[simp]
theorem fiberProjection_apply (i : I) (v : X →₀ V) (x : X) :
    fiberProjection R π i v x = if π x = i then v x else 0 := by
  rw [fiberProjection_eq_filter, filter_apply]

/-- The range of a fiber projection consists of the vectors supported on that fiber. -/
theorem range_fiberProjection (i : I) :
    LinearMap.range (fiberProjection R (V := V) π i) = supported V R {x | π x = i} := by
  rw [fiberProjection, LinearMap.range_comp, range_restrictDom, Submodule.map_top,
    Submodule.range_subtype]

/-- A single summand survives precisely in its own fiber. -/
@[simp]
theorem fiberProjection_single (i : I) (x : X) (z : V) :
    fiberProjection R π i (single x z) = if π x = i then single x z else 0 := by
  by_cases h : π x = i <;> simp [fiberProjection, h]

/-- Distinct fibers are disjoint, even for an infinite family. -/
theorem orthogonalIdempotents_fiberProjection :
    OrthogonalIdempotents (fiberProjection R (V := V) π) := by
  constructor
  · intro i
    refine lhom_ext' fun x => LinearMap.ext fun z => ?_
    by_cases h : π x = i <;> simp [mul_apply_eq_comp, LinearMap.comp_apply, h]
  · intro i j hij
    refine lhom_ext' fun x => LinearMap.ext fun z => ?_
    by_cases h : π x = j
    · simp [mul_apply_eq_comp, LinearMap.comp_apply, h, Ne.symm hij]
    · simp [mul_apply_eq_comp, LinearMap.comp_apply, h]

/-- Projection onto the fibers partitions the identity of the direct sum. -/
theorem completeOrthogonalIdempotents_fiberProjection [Fintype I] :
    CompleteOrthogonalIdempotents (fiberProjection R (V := V) π) where
  toOrthogonalIdempotents := orthogonalIdempotents_fiberProjection R π
  complete := by
    refine lhom_ext' fun x => LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sum_apply,
      one_apply_eq_self, fiberProjection_single]
    simp

end Finsupp
