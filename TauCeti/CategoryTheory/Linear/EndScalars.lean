/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism
import Mathlib.Algebra.Module.Submodule.Equiv
import TauCeti.CategoryTheory.Linear.Conj

/-!
# Objects whose endomorphisms are the scalars

If the structure map `R → End X` of an `R`-linear category is bijective, the space `X ⟶ X` is free
of rank one on the identity. `CategoryTheory.End.scalarEquiv` is this linear equivalence. For
nontrivial `R` the rank of `End X` is `Module.finrank_of_bijective_algebraMap`. The condition is
invariant under isomorphism, by `CategoryTheory.End.bijective_algebraMap_of_iso`.

This file is separate from `TauCeti.CategoryTheory.Linear.Endomorphism`, which a large part of the
library imports.
-/

public section

noncomputable section

namespace CategoryTheory.End

universe w v u

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X Y : C}

/-- If the endomorphisms of `X` are the scalars, the scalars are linearly equivalent to `X ⟶ X`, by
`r ↦ r • 𝟙 X`. -/
def scalarEquiv (h : Function.Bijective (algebraMap R (End X))) : R ≃ₗ[R] (X ⟶ X) :=
  (LinearEquiv.ofBijective (Algebra.linearMap R (End X)) h).trans End.linearEquiv

@[simp]
theorem scalarEquiv_apply (h : Function.Bijective (algebraMap R (End X))) (r : R) :
    scalarEquiv h r = r • 𝟙 X :=
  -- `scalarEquiv h` is the algebra map, read as a map to `X ⟶ X`.
  algebraMap_asHom r

/-- The scalar of the identity is `1`. With `map_smul`, the scalar of `r • 𝟙 X` is `r`. -/
@[simp]
theorem scalarEquiv_symm_id (h : Function.Bijective (algebraMap R (End X))) :
    (scalarEquiv h).symm (𝟙 X) = 1 := by
  rw [LinearEquiv.symm_apply_eq, scalarEquiv_apply, one_smul]

/-- Every endomorphism is its scalar times the identity. -/
@[simp]
theorem scalarEquiv_symm_smul_id (h : Function.Bijective (algebraMap R (End X))) (f : X ⟶ X) :
    (scalarEquiv h).symm f • 𝟙 X = f := by
  rw [← scalarEquiv_apply h, LinearEquiv.apply_symm_apply]

/-- If the endomorphisms of `X` are the scalars, so are those of every object isomorphic to `X`. -/
theorem bijective_algebraMap_of_iso (e : X ≅ Y) (h : Function.Bijective (algebraMap R (End X))) :
    Function.Bijective (algebraMap R (End Y)) := by
  rw [← (e.conjAlgEquiv R).toAlgHom.comp_algebraMap]
  exact (e.conjAlgEquiv R).bijective.comp h

end CategoryTheory.End
