/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import TauCeti.Algebra.GroupAction.AlgHom

/-!
# Permutation images on algebra maps

Precomposition with an algebra isomorphism commutes with the action by postcomposition.
Thus the image of the automorphism group on embeddings is independent of the source model.
-/

public section

/-- Changing the source by an algebra isomorphism transports the permutation image
of the automorphisms of the target. -/
theorem AlgEquiv.map_range_toPermHom_arrowCongr {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B)
    (C : Type*) [Semiring C] [Algebra R C] :
    (MulAction.toPermHom (C ≃ₐ[R] C) (A →ₐ[R] C)).range.map
        (e.arrowCongr (AlgEquiv.refl : C ≃ₐ[R] C)).permCongrHom.toMonoidHom =
      (MulAction.toPermHom (C ≃ₐ[R] C) (B →ₐ[R] C)).range := by
  rw [MonoidHom.map_range]
  congr 1
  ext σ φ x
  simp [AlgEquiv.arrowCongr, AlgEquiv.smul_algHom_apply]
