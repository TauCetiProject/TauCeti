/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ApproximateUnit
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Convexification of filters in normed rings

Replacing every member of a filter by its real convex hull preserves limits of real-linear maps
into real seminormed spaces (`Filter.Tendsto.lift'_convexHull`). For a nonunital seminormed ring
`A` over `ℝ`, this applies to left and right multiplication:

* `Filter.IsApproximateUnit.lift'_convexHull`: real convexification of an approximate unit yields
  a coarser approximate unit.
-/

public section

open Filter Topology

/-- Replacing every member of an approximate unit by its real convex hull yields a coarser
approximate unit. -/
theorem Filter.IsApproximateUnit.lift'_convexHull {A : Type*} [NonUnitalSeminormedRing A]
    [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {l : Filter A}
    (hl : l.IsApproximateUnit) :
    (l.lift' (convexHull ℝ)).IsApproximateUnit where
  tendsto_mul_left a :=
    (Filter.Tendsto.lift'_convexHull (f := LinearMap.mulLeft ℝ a)
      ((hl.tendsto_mul_left a).congr fun x => (LinearMap.mulLeft_apply ℝ a x).symm)).congr
        fun x => LinearMap.mulLeft_apply ℝ a x
  tendsto_mul_right a :=
    (Filter.Tendsto.lift'_convexHull (f := LinearMap.mulRight ℝ a)
      ((hl.tendsto_mul_right a).congr fun x => (LinearMap.mulRight_apply ℝ a x).symm)).congr
        fun x => LinearMap.mulRight_apply ℝ a x
  neBot := by
    have := hl.neBot
    exact (lift'_neBot_iff fun _ _ hst => convexHull_mono hst).mpr
      fun _ hs => (nonempty_of_mem hs).convexHull
