/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Endomorphisms that are a scalar plus a nilpotent

In an `R`-linear category, an endomorphism `e` for which `e - c • 𝟙 X` is nilpotent, with `c` a unit
of `R`, is an isomorphism. This applies to indecomposable objects of finite-dimensional linear
categories over an algebraically closed field, where every endomorphism has this form for some
scalar `c`, and `c ≠ 0` unless the endomorphism is nilpotent.

## Main results

* `CategoryTheory.Linear.isIso_of_isNilpotent_sub_smul`: a unit scalar plus a nilpotent
  endomorphism is an isomorphism.
-/

public section

namespace CategoryTheory.Linear

variable {R : Type*} [CommSemiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- If `e - c • 𝟙 X` is nilpotent and the scalar `c` is a unit, then `e` is an isomorphism. -/
theorem isIso_of_isNilpotent_sub_smul {X : C} {e : X ⟶ X} {c : R}
    (h : IsNilpotent (End.of (e - c • 𝟙 X))) (hc : IsUnit c) : IsIso e := by
  have he : algebraMap R (End X) c + End.of (e - c • 𝟙 X) = End.of e :=
    End.ext (by simp [End.algebraMap_asHom])
  rw [← isUnit_iff_isIso (End.of e), ← he]
  exact h.isUnit_add_left_of_commute (hc.map (algebraMap R (End X)))
    (Algebra.commute_algebraMap_right _ _)

end CategoryTheory.Linear
