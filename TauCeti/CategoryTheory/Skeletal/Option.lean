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

variable {C : Type*} [Category* C] (P Q : ObjectProperty C) (S : Q.FullSubcategory)

local notation "R" => (fun X : P.FullSubcategory ↦ Q X.obj)

private noncomputable def optionSkeletonMap :
    Option (Skeleton (FullSubcategory R)) → Skeleton Q.FullSubcategory :=
  fun o ↦ o.elim (toSkeleton S) (Q.lift (ι R ⋙ P.ι) fun X ↦ X.property).mapSkeleton.obj

variable (h : ∀ X : Q.FullSubcategory, P X.obj ↔ ¬ Nonempty (X.obj ≅ S.obj))

include h in
private theorem optionSkeletonMap_bijective : Function.Bijective (optionSkeletonMap P Q S) := by
  let G := Q.lift (ι R ⋙ P.ι) fun X ↦ X.property
  have hg (x) : G.mapSkeleton.obj x ≠ toSkeleton S := by
    rw [← toSkeleton_fromSkeleton_obj x, Functor.mapSkeleton_obj_toSkeleton]
    let X := (fromSkeleton _).obj x
    exact mt (Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso X.property S.property).mp
      ((h ⟨X.obj.obj, X.property⟩).mp X.obj.property)
  constructor
  · rintro (_ | x) (_ | y) he
    · rfl
    · exact (hg y he.symm).elim
    · exact (hg x he).elim
    · let e := Q.liftCompιIso (ι R ⋙ P.ι) fun X ↦ X.property
      have : G.Full := Functor.Full.of_comp_faithful_iso e
      have : G.Faithful := Functor.Faithful.of_comp_iso e
      exact congrArg some (G.mapSkeleton_injective he)
  · intro y
    rw [← toSkeleton_fromSkeleton_obj y]
    let Y := (fromSkeleton _).obj y
    by_cases hY : Nonempty (Y.obj ≅ S.obj)
    · exact ⟨none,
        ((Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso Y.property S.property).mpr hY).symm⟩
    · refine ⟨some (toSkeleton (⟨⟨Y.obj, (h Y).mpr hY⟩, Y.property⟩ : FullSubcategory R)), ?_⟩
      rw [optionSkeletonMap, Option.elim_some, Functor.mapSkeleton_obj_toSkeleton]
      rfl

/-- Adjoin a single omitted class to the skeleton of a restriction of `Q`. -/
noncomputable def optionSkeletonEquiv :
    Option (Skeleton (FullSubcategory R)) ≃ Skeleton Q.FullSubcategory :=
  Equiv.ofBijective _ (optionSkeletonMap_bijective P Q S h)

/-- The extra point represents the omitted class. -/
@[simp]
theorem optionSkeletonEquiv_none : optionSkeletonEquiv P Q S h none = toSkeleton S := by
  rw [optionSkeletonEquiv, Equiv.ofBijective_apply, optionSkeletonMap, Option.elim_none]

/-- On a class satisfying both properties, forget the proof of the first one. -/
@[simp]
theorem optionSkeletonEquiv_some (X : FullSubcategory R) :
    optionSkeletonEquiv P Q S h (some (toSkeleton X)) = toSkeleton ⟨X.obj.obj, X.property⟩ := by
  rw [optionSkeletonEquiv, Equiv.ofBijective_apply, optionSkeletonMap, Option.elim_some,
    Functor.mapSkeleton_obj_toSkeleton]
  rfl

/-- The omitted class corresponds to the extra point. -/
@[simp]
theorem optionSkeletonEquiv_symm_toSkeleton_self :
    (optionSkeletonEquiv P Q S h).symm (toSkeleton S) = none :=
  (optionSkeletonEquiv P Q S h).symm_apply_eq.mpr (optionSkeletonEquiv_none P Q S h).symm

/-- A representative satisfying `P` lifts to the restricted subcategory. -/
theorem optionSkeletonEquiv_symm_toSkeleton (X : Q.FullSubcategory) (hX : P X.obj) :
    (optionSkeletonEquiv P Q S h).symm (toSkeleton X) =
      some (toSkeleton (⟨⟨X.obj, hX⟩, X.property⟩ : FullSubcategory R)) :=
  (optionSkeletonEquiv P Q S h).symm_apply_eq.mpr
    (optionSkeletonEquiv_some P Q S h ⟨⟨X.obj, hX⟩, X.property⟩).symm

end CategoryTheory.ObjectProperty
