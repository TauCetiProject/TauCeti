/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Algebra maps out of a free group algebra

`MonoidAlgebra.algHom_ext_freeGroup` reduces equality of algebra maps to agreement on the
free generators, without having to check their inverses or arbitrary group elements.
-/

public section

namespace MonoidAlgebra

/-- Algebra maps out of the group algebra of a free group are determined by the images of
its free generators. -/
@[ext high]
theorem algHom_ext_freeGroup {k A α : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {F G : MonoidAlgebra k (FreeGroup α) →ₐ[k] A}
    (h : ∀ a, F (of k _ (FreeGroup.of a)) = G (of k _ (FreeGroup.of a))) : F = G := by
  apply (lift k A _).symm.injective
  apply FreeGroup.ext_hom
  intro a
  simpa only [lift_symm_apply, of_apply] using h a

end MonoidAlgebra
