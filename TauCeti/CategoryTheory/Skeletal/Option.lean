/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Skeletal

/-!
# Adjoining a single isomorphism class

If `P` excludes just the class of `S` among objects satisfying `Q`, adjoining
`none` to the classes satisfying both properties recovers all classes of `Q`.
The two properties need not be invariant under all isomorphisms in the ambient
category.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- Adjoin a single omitted class to the skeleton of a restriction of `Q`. -/
noncomputable def optionSkeletonEquiv {C : Type*} [Category* C] (P Q : ObjectProperty C)
    (S : Q.FullSubcategory) (h : ∀ X : Q.FullSubcategory, P X.obj ↔ ¬ Nonempty (X.obj ≅ S.obj)) :
    Option (Skeleton (ObjectProperty.FullSubcategory fun X : P.FullSubcategory ↦ Q X.obj)) ≃
      Skeleton Q.FullSubcategory := by
  let R : ObjectProperty P.FullSubcategory := fun X ↦ Q X.obj
  let f : R.FullSubcategory → Skeleton Q.FullSubcategory :=
    fun X ↦ toSkeleton ⟨X.obj.obj, X.property⟩
  have hf : ∀ X Y : R.FullSubcategory, Nonempty (X.obj ≅ Y.obj) → f X = f Y :=
    fun X Y e ↦ (Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).mpr (e.map P.ι.mapIso)
  let g := R.skeletonLift f hf
  have hg (x) : g x ≠ toSkeleton S := by
    rw [← toSkeleton_fromSkeleton_obj x]
    simp only [g, ObjectProperty.skeletonLift_toSkeleton]
    let X := (fromSkeleton _).obj x
    exact mt (Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso X.property S.property).mp
      ((h ⟨X.obj.obj, X.property⟩).mp X.obj.property)
  refine Equiv.ofBijective (fun o ↦ o.elim (toSkeleton S) g) ⟨?_, ?_⟩
  · rintro (_ | x) (_ | y) he
    · rfl
    · exact (hg y he.symm).elim
    · exact (hg x he).elim
    · rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at he ⊢
      simp only [Option.elim, g, ObjectProperty.skeletonLift_toSkeleton, f] at he
      refine congrArg some ((R.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).mpr ?_)
      exact P.fullyFaithfulι.isoEquiv.nonempty_congr.mpr
        ((Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).mp he)
  · intro y
    rw [← toSkeleton_fromSkeleton_obj y]
    let Y := (fromSkeleton _).obj y
    by_cases hY : Nonempty (Y.obj ≅ S.obj)
    · exact ⟨none,
        ((Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso Y.property S.property).mpr hY).symm⟩
    · refine ⟨some (toSkeleton (⟨⟨Y.obj, (h Y).mpr hY⟩, Y.property⟩ : R.FullSubcategory)), ?_⟩
      simp only [Option.elim, g, ObjectProperty.skeletonLift_toSkeleton, f, Y]

/-- The extra point represents the omitted class. -/
@[simp]
theorem optionSkeletonEquiv_none {C : Type*} [Category* C] (P Q : ObjectProperty C)
    (S : Q.FullSubcategory) (h : ∀ X : Q.FullSubcategory, P X.obj ↔ ¬ Nonempty (X.obj ≅ S.obj)) :
    optionSkeletonEquiv P Q S h none = toSkeleton S := (rfl)

/-- On a class satisfying both properties, forget the proof of the first one. -/
@[simp]
theorem optionSkeletonEquiv_some {C : Type*} [Category* C] (P Q : ObjectProperty C)
    (S : Q.FullSubcategory) (h : ∀ X : Q.FullSubcategory, P X.obj ↔ ¬ Nonempty (X.obj ≅ S.obj))
    (X : ObjectProperty.FullSubcategory fun X : P.FullSubcategory ↦ Q X.obj) :
    optionSkeletonEquiv P Q S h (some (toSkeleton X)) = toSkeleton ⟨X.obj.obj, X.property⟩ := by
  simp [optionSkeletonEquiv, Equiv.ofBijective, Option.elim]

end CategoryTheory.ObjectProperty
