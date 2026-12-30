/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Convex polytopes

A *convex polytope* in a real vector space is the convex hull of a finite set of points. This file
contains only the definition; vertices and faces are studied in
`TauCeti.Geometry.Convex.Polytope.Basic`.

## Main definitions

* `TauCeti.IsConvexPolytope P`: the set `P` is the convex hull of a finite set.
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A **convex polytope** in a real vector space: the convex hull of a finite set. The empty set is
a convex polytope. -/
def IsConvexPolytope (P : Set E) : Prop :=
  ∃ S : Set E, S.Finite ∧ convexHull ℝ S = P

/-- A set is a convex polytope exactly when it is the convex hull of a finite set. -/
theorem isConvexPolytope_iff :
    IsConvexPolytope P ↔ ∃ S : Set E, S.Finite ∧ convexHull ℝ S = P := Iff.rfl

/-- The convex hull of a finite set is a convex polytope. -/
theorem _root_.Set.Finite.isConvexPolytope_convexHull {S : Set E} (hS : S.Finite) :
    IsConvexPolytope (convexHull ℝ S) :=
  ⟨S, hS, rfl⟩

end TauCeti
