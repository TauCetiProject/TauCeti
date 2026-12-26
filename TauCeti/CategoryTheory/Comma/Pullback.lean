/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic

/-!
# Comma categories as pullbacks

Let `L : A ⥤ T` and `R : B ⥤ T` be functors. A functor from a category `J` to `Comma L R` consists
of functors `F : J ⥤ A` and `K : J ⥤ B` and a natural transformation `F ⋙ L ⟶ K ⋙ R`
(`CategoryTheory.Comma.lift`).

For a functor `G : B' ⥤ B`, the comma category `Comma L (G ⋙ R)` is the strict pullback of `G`
along the projection `Comma L R ⥤ B`. As the objects of these categories lie in different universes
in general, this is stated as the universal property for functors from a category in any universes:
a functor to `Comma L (G ⋙ R)` is determined by its composites with `Comma.preRight L G R` and
`Comma.snd L (G ⋙ R)`, and every compatible pair of functors comes from one. The pullback square in
`Cat` for structured arrows, `CategoryTheory.StructuredArrow.isPullback_proj_pre`, is a special
case.

## Main declarations

* `CategoryTheory.Comma.lift`: the functor to a comma category with given components. Every functor
  to a comma category has this form, by `CategoryTheory.Comma.exists_lift_eq`.
* `CategoryTheory.Comma.functor_ext_of_comp_preRight` and
  `CategoryTheory.Comma.exists_comp_preRight_eq_and_comp_snd_eq`: uniqueness and existence of the
  functor to `Comma L (G ⋙ R)` with given composites.
-/

public section

namespace CategoryTheory.Comma

variable {J A B B' T : Type*} [Category* J] [Category* A] [Category* B] [Category* B'] [Category* T]
  {L : A ⥤ T} {G : B' ⥤ B} {R : B ⥤ T}

/-- The functor to a comma category given by its components: functors to `A` and to `B` and a
natural transformation between their composites to `T`. -/
@[expose, simps]
def lift (F : J ⥤ A) (K : J ⥤ B) (α : F ⋙ L ⟶ K ⋙ R) : J ⥤ Comma L R where
  obj j := ⟨F.obj j, K.obj j, α.app j⟩
  map f := ⟨F.map f, K.map f, α.naturality f⟩

/-- The first component of `lift F K α` is `F`. -/
@[simp]
lemma lift_comp_fst (F : J ⥤ A) (K : J ⥤ B) (α : F ⋙ L ⟶ K ⋙ R) :
    lift F K α ⋙ fst L R = F := (rfl)

/-- The second component of `lift F K α` is `K`. -/
@[simp]
lemma lift_comp_snd (F : J ⥤ A) (K : J ⥤ B) (α : F ⋙ L ⟶ K ⋙ R) :
    lift F K α ⋙ snd L R = K := (rfl)

/-- Every functor `H` to a comma category is the lift of its components. -/
@[simp]
lemma lift_fst_snd_natTrans (H : J ⥤ Comma L R) :
    lift (H ⋙ fst L R) (H ⋙ snd L R) (Functor.whiskerLeft H (natTrans L R)) = H := (rfl)

/-- Every functor to a comma category is given by its components. -/
lemma exists_lift_eq (H : J ⥤ Comma L R) : ∃ F K α, lift F K α = H :=
  ⟨_, _, _, lift_fst_snd_natTrans H⟩

/-- A functor to `Comma L (G ⋙ R)` is determined by its composites with the functors to `Comma L R`
and to `B'`. -/
theorem functor_ext_of_comp_preRight {H H' : J ⥤ Comma L (G ⋙ R)}
    (h : H ⋙ preRight L G R = H' ⋙ preRight L G R)
    (h' : H ⋙ snd L (G ⋙ R) = H' ⋙ snd L (G ⋙ R)) : H = H' := by
  obtain ⟨F, K, α, rfl⟩ := exists_lift_eq H
  obtain ⟨F', K', α', rfl⟩ := exists_lift_eq H'
  -- The components of `lift F K α` are `F` and `K` by definition.
  obtain rfl : F = F' := congrArg (· ⋙ fst L R) h
  obtain rfl : K = K' := h'
  obtain rfl : α = α' := by
    ext j
    exact eq_of_heq (Comma.mk.inj (Functor.congr_obj h j)).2.2
  rfl

/-- The comma category `Comma L (G ⋙ R)` is the strict pullback of `G` along the projection
`Comma L R ⥤ B`: a functor to `Comma L R` and a functor to `B'` with the same composite to `B` come
from a functor to `Comma L (G ⋙ R)`. It is unique by
`CategoryTheory.Comma.functor_ext_of_comp_preRight`. -/
theorem exists_comp_preRight_eq_and_comp_snd_eq (H : J ⥤ Comma L R) (K : J ⥤ B')
    (h : H ⋙ snd L R = K ⋙ G) :
    ∃ F : J ⥤ Comma L (G ⋙ R), F ⋙ preRight L G R = H ∧ F ⋙ snd L (G ⋙ R) = K := by
  obtain ⟨F, K', α, rfl⟩ := exists_lift_eq H
  -- The second component of `lift F K' α` is `K'` by definition.
  obtain rfl : K' = K ⋙ G := h
  exact ⟨lift F K α, rfl, rfl⟩

end CategoryTheory.Comma
