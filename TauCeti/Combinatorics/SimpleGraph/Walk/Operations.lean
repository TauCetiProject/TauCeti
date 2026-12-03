/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Transporting walk endpoints

Copying a walk along endpoint equalities preserves the walk up to heterogeneous equality.
This allows comparisons of walks whose endpoints are presented in different ways.
-/

public section

namespace SimpleGraph.Walk

/-- Copying a walk along endpoint equalities preserves it up to heterogeneous equality. -/
theorem copy_heq {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') : HEq (p.copy hu hv) p := by
  subst u' v'
  exact heq_of_eq (copy_rfl_rfl p)

end SimpleGraph.Walk
