/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Indecomposable objects up to isomorphism

An equivalence of categories induces a bijection on indecomposable classes.
On representatives the two directions apply the functor and its inverse.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Equivalence

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] [HasZeroMorphisms D] [HasBinaryBiproducts D] (e : C ≌ D)

/-- An equivalence identifies the isomorphism classes of indecomposable objects. -/
noncomputable def indecomposableSkeletonEquiv :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := C))) ≃
      Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := D))) := by
  let P : ObjectProperty D := Indecomposable
  letI : P.IsClosedUnderIsomorphisms := ⟨fun i hi ↦ Indecomposable.of_iso hi i⟩
  exact (e.congrFullSubcategory (Q := P) (P := Indecomposable)
    (funext fun X ↦ propext (e.indecomposable_functor_obj_iff X))).skeletonIsoCat.objEquiv

/-- Forward transport on representatives is induced by the functor. -/
@[simp]
theorem indecomposableSkeletonEquiv_toSkeleton {X : C} (hX : Indecomposable X) :
    e.indecomposableSkeletonEquiv (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, e.indecomposable_functor_obj hX⟩ := by
  unfold indecomposableSkeletonEquiv
  rw [IsoCat.objEquiv_apply]
  exact Functor.mapSkeleton_obj_toSkeleton _ _

/-- Backward transport on representatives is induced by the inverse functor. -/
@[simp]
theorem indecomposableSkeletonEquiv_symm_toSkeleton {Y : D} (hY : Indecomposable Y) :
    e.indecomposableSkeletonEquiv.symm (toSkeleton ⟨Y, hY⟩) =
      toSkeleton ⟨_, e.symm.indecomposable_functor_obj hY⟩ := by
  rw [Equiv.symm_apply_eq, indecomposableSkeletonEquiv_toSkeleton]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (e.counitIso.app Y).symm)

end CategoryTheory.Equivalence
