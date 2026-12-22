/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-!
# Propagating pentagons across the associahedron

A tensor bifunctor and a natural associator need not satisfy the pentagon. The boundary of the
five-object associahedron nevertheless relates its six pentagon faces: the remaining three faces
commute by naturality. This permits propagation of pentagons before a monoidal category has been
constructed.

`CategoryTheory.Functor.PentagonAt` is the pointwise pentagon for a tensor bifunctor and a natural
associator, without a tensor unit. Any one of the six pentagon faces follows from the other five:

* `pentagonAt_tensor_outer_iff` relates the faces at `(A ⊗ B, C, D, E)` and
  `(A, B, C, D ⊗ E)`. These propagate pentagons through the first or fourth tensor slot.
* `pentagonAt_tensor_second` and `pentagonAt_tensor_third` recover the two middle faces.
* `pentagonAt_whisker_left` and `pentagonAt_whisker_right` recover the whiskered faces.

The whiskered faces are assumed and concluded only after whiskering; tensoring need not be
faithful. All arrows in the boundary are isomorphisms, so composing with the paths leading to or
from a face does not change whether it commutes.

The bifunctor interface follows Mathlib's `MonoidalCategory.ofBifunctor` (Dagur Asgeirsson).
`forall_pentagonAt_iff` identifies the pointwise hypothesis with the equality of natural
transformations used by that constructor.
-/

public section

namespace CategoryTheory.Functor

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] (T : 𝒞 ⥤ 𝒞 ⥤ 𝒞)
  (α : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T)

local notation:70 X:71 " ⊗ " Y:70 => Functor.obj (Functor.obj T X) Y
local notation:81 X:81 " ◁ " f:81 => Functor.map (Functor.obj T X) f
local notation:81 f:81 " ▷ " Y:82 => NatTrans.app (Functor.map T f) Y
local notation "α₀" => fun (X Y Z : 𝒞) ↦ Iso.app (Iso.app (Iso.app α X) Y) Z

/-- The pentagon equation at four objects for a tensor bifunctor with a natural associator.
No unit or pentagon axiom is assumed. -/
def PentagonAt (A B C D : 𝒞) : Prop :=
  (α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom =
    (α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom

/-- The pointwise pentagon expressed as its two paths of associators. -/
@[simp]
theorem pentagonAt_iff (A B C D : 𝒞) :
    T.PentagonAt α A B C D ↔
      (α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom =
        (α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom := Iff.rfl

/-- Pointwise pentagons are equivalent to Mathlib's pentagon between quadrifunctors.
This is the pentagon hypothesis of `MonoidalCategory.ofBifunctor`. -/
theorem forall_pentagonAt_iff :
    (∀ A B C D, T.PentagonAt α A B C D) ↔
      MonoidalCategory.ofBifunctor.Pentagon.firstMap T α =
        MonoidalCategory.ofBifunctor.Pentagon.secondMap T α := by
  constructor
  · intro h
    ext A B C D
    exact h A B C D
  · intro h A B C D
    exact NatTrans.congr_app (NatTrans.congr_app
      (NatTrans.congr_app (NatTrans.congr_app h A) B) C) D

-- The three square faces of the associahedron are naturality in the first, middle and last
-- variables. Keeping them separate makes clear that no pentagon axiom is used here.
private theorem square_left (A B C D E : 𝒞) :
    ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ (A ⊗ (B ⊗ C)) D E).hom =
      (α₀ ((A ⊗ B) ⊗ C) D E).hom ≫ (α₀ A B C).hom ▷ (D ⊗ E) := by
  exact NatTrans.congr_app
    (NatTrans.congr_app (α.hom.naturality (α₀ A B C).hom) D) E

private theorem square_middle (A B C D E : 𝒞) :
    (A ◁ (α₀ B C D).hom) ▷ E ≫ (α₀ A (B ⊗ (C ⊗ D)) E).hom =
      (α₀ A ((B ⊗ C) ⊗ D) E).hom ≫ A ◁ ((α₀ B C D).hom ▷ E) := by
  exact NatTrans.congr_app ((α.hom.app A).naturality (α₀ B C D).hom) E

private theorem square_right (A B C D E : 𝒞) :
    (A ⊗ B) ◁ (α₀ C D E).hom ≫ (α₀ A B (C ⊗ (D ⊗ E))).hom =
      (α₀ A B ((C ⊗ D) ⊗ E)).hom ≫ A ◁ (B ◁ (α₀ C D E).hom) := by
  exact ((α.hom.app A).app B).naturality (α₀ C D E).hom

private theorem outer_boundary (A B C D E : 𝒞)
    (h₀ : ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E)
    (h₁ : A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom))
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E) :
    (α₀ (A ⊗ B) C D).hom ▷ E ≫ (α₀ (A ⊗ B) (C ⊗ D) E).hom ≫
        (A ⊗ B) ◁ (α₀ C D E).hom ≫ (α₀ A B (C ⊗ (D ⊗ E))).hom =
      (α₀ ((A ⊗ B) ⊗ C) D E).hom ≫ (α₀ A B C).hom ▷ (D ⊗ E) ≫
        (α₀ A (B ⊗ C) (D ⊗ E)).hom ≫ A ◁ (α₀ B C (D ⊗ E)).hom := by
  simp only [pentagonAt_iff] at h₃ h₄
  simp only [Functor.map_comp, NatTrans.comp_app] at h₀ h₁
  calc
    _ = (α₀ (A ⊗ B) C D).hom ▷ E ≫ (α₀ (A ⊗ B) (C ⊗ D) E).hom ≫
        (α₀ A B ((C ⊗ D) ⊗ E)).hom ≫ A ◁ (B ◁ (α₀ C D E).hom) := by
      rw [square_right]
    _ = (α₀ (A ⊗ B) C D).hom ▷ E ≫ (α₀ A B (C ⊗ D)).hom ▷ E ≫
        (α₀ A (B ⊗ (C ⊗ D)) E).hom ≫ A ◁ (α₀ B (C ⊗ D) E).hom ≫
        A ◁ (B ◁ (α₀ C D E).hom) := by
      rw [← reassoc_of% h₄]
    _ = ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ A (B ⊗ C) D).hom ▷ E ≫
        (A ◁ (α₀ B C D).hom) ▷ E ≫ (α₀ A (B ⊗ (C ⊗ D)) E).hom ≫
        A ◁ (α₀ B (C ⊗ D) E).hom ≫ A ◁ (B ◁ (α₀ C D E).hom) := by
      rw [reassoc_of% h₀]
    _ = ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ A (B ⊗ C) D).hom ▷ E ≫
        (α₀ A ((B ⊗ C) ⊗ D) E).hom ≫ A ◁ ((α₀ B C D).hom ▷ E) ≫
        A ◁ (α₀ B (C ⊗ D) E).hom ≫ A ◁ (B ◁ (α₀ C D E).hom) := by
      rw [reassoc_of% square_middle T α A B C D E]
    _ = ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ A (B ⊗ C) D).hom ▷ E ≫
        (α₀ A ((B ⊗ C) ⊗ D) E).hom ≫ A ◁ (α₀ (B ⊗ C) D E).hom ≫
        A ◁ (α₀ B C (D ⊗ E)).hom := by
      rw [h₁]
    _ = ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ (A ⊗ (B ⊗ C)) D E).hom ≫
        (α₀ A (B ⊗ C) (D ⊗ E)).hom ≫ A ◁ (α₀ B C (D ⊗ E)).hom := by
      rw [reassoc_of% h₃]
    _ = _ := by rw [reassoc_of% square_left T α A B C D E]

/-- The two outer pentagon faces of the five-object associahedron are equivalent if its other
four pentagon faces commute. The two tensor-whiskered faces are assumed only after whiskering;
no faithfulness of tensoring, unit or monoidal structure is required. -/
theorem pentagonAt_tensor_outer_iff (A B C D E : 𝒞)
    (h₀ : ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E)
    (h₁ : A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom))
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E) :
    T.PentagonAt α (A ⊗ B) C D E ↔ T.PentagonAt α A B C (D ⊗ E) := by
  have h := outer_boundary T α A B C D E h₀ h₁ h₃ h₄
  simp only [pentagonAt_iff]
  constructor
  · intro h₂
    apply (cancel_epi (α₀ ((A ⊗ B) ⊗ C) D E).hom).mp
    rw [← h]
    simpa only [Category.assoc] using congrArg
      (fun f ↦ f ≫ (α₀ A B (C ⊗ (D ⊗ E))).hom) h₂
  · intro h₅
    apply (cancel_mono (α₀ A B (C ⊗ (D ⊗ E))).hom).mp
    simp only [Category.assoc]
    rw [h, h₅]

/-- Pentagon propagation between the first and fourth tensor slots, assuming the two
unwhiskered pentagons and the two middle faces. This form can be applied directly in induction
arguments on tensor products. -/
theorem pentagonAt_tensor_outer_iff_of_pentagonAt (A B C D E : 𝒞)
    (h₀ : T.PentagonAt α A B C D) (h₁ : T.PentagonAt α B C D E)
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E) :
    T.PentagonAt α (A ⊗ B) C D E ↔ T.PentagonAt α A B C (D ⊗ E) :=
  T.pentagonAt_tensor_outer_iff α A B C D E
    (congrArg (fun f ↦ f ▷ E) h₀) (congrArg (fun f ↦ A ◁ f) h₁) h₃ h₄

-- The other route across the boundary uses the two outer faces and the first and last
-- naturality squares. It lets us recover any of the four remaining pentagon faces.
private theorem middle_boundary (A B C D E : 𝒞)
    (h₂ : T.PentagonAt α (A ⊗ B) C D E)
    (h₅ : T.PentagonAt α A B C (D ⊗ E)) :
    (α₀ (A ⊗ B) C D).hom ▷ E ≫ (α₀ (A ⊗ B) (C ⊗ D) E).hom ≫
        (α₀ A B ((C ⊗ D) ⊗ E)).hom ≫ A ◁ (B ◁ (α₀ C D E).hom) =
      ((α₀ A B C).hom ▷ D) ▷ E ≫ (α₀ (A ⊗ (B ⊗ C)) D E).hom ≫
        (α₀ A (B ⊗ C) (D ⊗ E)).hom ≫ A ◁ (α₀ B C (D ⊗ E)).hom := by
  simp only [pentagonAt_iff] at h₂ h₅
  calc
    _ = (α₀ (A ⊗ B) C D).hom ▷ E ≫ (α₀ (A ⊗ B) (C ⊗ D) E).hom ≫
        (A ⊗ B) ◁ (α₀ C D E).hom ≫ (α₀ A B (C ⊗ (D ⊗ E))).hom := by
      rw [square_right]
    _ = (α₀ ((A ⊗ B) ⊗ C) D E).hom ≫ (α₀ (A ⊗ B) C (D ⊗ E)).hom ≫
        (α₀ A B (C ⊗ (D ⊗ E))).hom := by
      rw [reassoc_of% h₂]
    _ = (α₀ ((A ⊗ B) ⊗ C) D E).hom ≫ (α₀ A B C).hom ▷ (D ⊗ E) ≫
        (α₀ A (B ⊗ C) (D ⊗ E)).hom ≫ A ◁ (α₀ B C (D ⊗ E)).hom := by
      rw [h₅]
    _ = _ := by rw [reassoc_of% square_left T α A B C D E]

/-- The pentagon with a tensor product in its second slot follows from the other five
pentagon faces of the five-object associahedron. -/
theorem pentagonAt_tensor_second (A B C D E : 𝒞)
    (h₀ : ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E)
    (h₁ : A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom))
    (h₂ : T.PentagonAt α (A ⊗ B) C D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E)
    (h₅ : T.PentagonAt α A B C (D ⊗ E)) :
    T.PentagonAt α A (B ⊗ C) D E := by
  have h := middle_boundary T α A B C D E h₂ h₅
  simp only [pentagonAt_iff] at h₄ ⊢
  simp only [Functor.map_comp, NatTrans.comp_app] at h₀ h₁
  rw [← reassoc_of% h₄, ← reassoc_of% h₀,
    reassoc_of% square_middle T α A B C D E, h₁] at h
  apply (cancel_epi (((α₀ A B C).hom ▷ D) ▷ E)).mp
  apply (cancel_mono (A ◁ (α₀ B C (D ⊗ E)).hom)).mp
  simpa only [Category.assoc] using h

/-- The pentagon with a tensor product in its third slot follows from the other five
pentagon faces of the five-object associahedron. -/
theorem pentagonAt_tensor_third (A B C D E : 𝒞)
    (h₀ : ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E)
    (h₁ : A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom))
    (h₂ : T.PentagonAt α (A ⊗ B) C D E)
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₅ : T.PentagonAt α A B C (D ⊗ E)) :
    T.PentagonAt α A B (C ⊗ D) E := by
  have h := middle_boundary T α A B C D E h₂ h₅
  simp only [pentagonAt_iff] at h₃ ⊢
  simp only [Functor.map_comp, NatTrans.comp_app] at h₀ h₁
  rw [← reassoc_of% h₃, ← h₁, ← reassoc_of% square_middle T α A B C D E,
    reassoc_of% h₀] at h
  apply (cancel_epi ((α₀ (A ⊗ B) C D).hom ▷ E)).mp
  apply (cancel_mono (A ◁ (B ◁ (α₀ C D E).hom))).mp
  simpa only [Category.assoc] using h.symm

/-- The left-whiskered pentagon face follows from the other five pentagon faces.
The conclusion is the equation after tensoring on the left, since tensoring need not be
faithful. -/
theorem pentagonAt_whisker_left (A B C D E : 𝒞)
    (h₀ : ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E)
    (h₂ : T.PentagonAt α (A ⊗ B) C D E)
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E)
    (h₅ : T.PentagonAt α A B C (D ⊗ E)) :
    A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom) := by
  have h := middle_boundary T α A B C D E h₂ h₅
  simp only [pentagonAt_iff] at h₃ h₄
  simp only [Functor.map_comp, NatTrans.comp_app] at h₀ ⊢
  rw [← reassoc_of% h₄, ← reassoc_of% h₀,
    reassoc_of% square_middle T α A B C D E, ← reassoc_of% h₃] at h
  apply (cancel_epi ((((α₀ A B C).hom ▷ D) ▷ E) ≫
    (α₀ A (B ⊗ C) D).hom ▷ E ≫ (α₀ A ((B ⊗ C) ⊗ D) E).hom)).mp
  simpa only [Category.assoc] using h

/-- The right-whiskered pentagon face follows from the other five pentagon faces.
The conclusion is the equation after tensoring on the right, since tensoring need not be
faithful. -/
theorem pentagonAt_whisker_right (A B C D E : 𝒞)
    (h₁ : A ◁ ((α₀ B C D).hom ▷ E ≫ (α₀ B (C ⊗ D) E).hom ≫ B ◁ (α₀ C D E).hom) =
      A ◁ ((α₀ (B ⊗ C) D E).hom ≫ (α₀ B C (D ⊗ E)).hom))
    (h₂ : T.PentagonAt α (A ⊗ B) C D E)
    (h₃ : T.PentagonAt α A (B ⊗ C) D E)
    (h₄ : T.PentagonAt α A B (C ⊗ D) E)
    (h₅ : T.PentagonAt α A B C (D ⊗ E)) :
    ((α₀ A B C).hom ▷ D ≫ (α₀ A (B ⊗ C) D).hom ≫ A ◁ (α₀ B C D).hom) ▷ E =
      ((α₀ (A ⊗ B) C D).hom ≫ (α₀ A B (C ⊗ D)).hom) ▷ E := by
  have h := middle_boundary T α A B C D E h₂ h₅
  simp only [pentagonAt_iff] at h₃ h₄
  simp only [Functor.map_comp, NatTrans.comp_app] at h₁ ⊢
  rw [← reassoc_of% h₄, ← reassoc_of% h₃, ← h₁,
    ← reassoc_of% square_middle T α A B C D E] at h
  apply (cancel_mono ((α₀ A (B ⊗ (C ⊗ D)) E).hom ≫
    A ◁ (α₀ B (C ⊗ D) E).hom ≫ A ◁ (B ◁ (α₀ C D E).hom))).mp
  simpa only [Category.assoc] using h.symm

end CategoryTheory.Functor
