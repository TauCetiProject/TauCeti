/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Skeletal

/-!
# Connected components of a groupoid

In a groupoid every arrow is invertible, so a zigzag of arrows composes to a single isomorphism:
two objects are joined by a zigzag exactly when they are isomorphic
(`TauCeti.CategoryTheory.zigzag_iff_nonempty_iso`). Hence the connected components of a groupoid
are its isomorphism classes, `ConnectedComponents C ≃ Skeleton C`
(`TauCeti.CategoryTheory.connectedComponentsEquivSkeleton`), naturally in functors.

For a category that is not a groupoid the two notions differ: in a category with an initial
object all objects lie in one connected component, while the isomorphism classes can be many.
-/

public section

namespace TauCeti

namespace CategoryTheory

open _root_.CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [IsGroupoid C]

/-- In a groupoid, two objects are joined by a zigzag of arrows exactly when they are
isomorphic. -/
theorem zigzag_iff_nonempty_iso {X Y : C} : Zigzag X Y ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ .of_hom e.hom⟩
  induction h with
  | refl => exact ⟨Iso.refl _⟩
  | tail _ h ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · exact ⟨e ≪≫ asIso f⟩
    · exact ⟨e ≪≫ (asIso f).symm⟩

variable (C) in
/-- The connected components of a groupoid are its isomorphism classes: the component of `X`
corresponds to the isomorphism class of `X`. -/
noncomputable def connectedComponentsEquivSkeleton : ConnectedComponents C ≃ Skeleton C :=
  Equiv.ofBijective
    (Quotient.lift toSkeleton fun _ _ h ↦
      toSkeleton_eq_toSkeleton_iff.2 (zigzag_iff_nonempty_iso.1 h))
    ⟨fun p q ↦ Quotient.inductionOn₂ p q fun _ _ h ↦
      Quotient.sound (zigzag_iff_nonempty_iso.2 (toSkeleton_eq_toSkeleton_iff.1 h)),
      fun X ↦ ⟨.mk ((fromSkeleton C).obj X), toSkeleton_fromSkeleton_obj X⟩⟩

/-- The component of `X` corresponds to the isomorphism class of `X`. -/
@[simp]
lemma connectedComponentsEquivSkeleton_mk (X : C) :
    connectedComponentsEquivSkeleton C (.mk X) = toSkeleton X :=
  (rfl)

/-- The isomorphism class of `X` corresponds to the component of `X`. -/
@[simp]
lemma connectedComponentsEquivSkeleton_symm_toSkeleton (X : C) :
    (connectedComponentsEquivSkeleton C).symm (toSkeleton X) = .mk X :=
  (Equiv.symm_apply_eq _).2 (connectedComponentsEquivSkeleton_mk X).symm

/-- The identification of components with isomorphism classes is natural in functors between
groupoids. -/
theorem connectedComponentsEquivSkeleton_mapConnectedComponents {D : Type u₂} [Category.{v₂} D]
    [IsGroupoid D] (F : C ⥤ D) (x : ConnectedComponents C) :
    connectedComponentsEquivSkeleton D (F.mapConnectedComponents x) =
      F.mapSkeleton.obj (connectedComponentsEquivSkeleton C x) := by
  induction x using Quotient.inductionOn with | h X => ?_
  rw [Functor.mapConnectedComponents_mk, connectedComponentsEquivSkeleton_mk,
    connectedComponentsEquivSkeleton_mk, Functor.mapSkeleton_obj_toSkeleton]

end CategoryTheory

end TauCeti
