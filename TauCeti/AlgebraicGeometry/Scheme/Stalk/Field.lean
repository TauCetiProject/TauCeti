/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Properties

/-!
# The local ring of the spectrum of a field

The spectrum of a field `K` has one point, and its local ring there is a field
(`AlgebraicGeometry.Spec.isField_stalk`). So the maximal ideal of this local ring is zero, and a
morphism to `Spec K` imposes no condition on the local rings of its source: this is why the
multiplicities of a cycle over a field are the lengths of the local rings themselves.
-/

public section

namespace AlgebraicGeometry

universe u

/-- The local ring of the spectrum of a field is a field. -/
theorem Spec.isField_stalk {K : Type u} [Field K] (s : Spec (.of K)) :
    IsField ((Spec (.of K)).presheaf.stalk s) := by
  refine isField_stalk_of_closure_mem_irreducibleComponents _ s ?_
  have h : closure {s} = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ subset_closure (Subsingleton.elim t s)
  rw [h, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

end AlgebraicGeometry
