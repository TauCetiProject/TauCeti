/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic

/-!
# Comma categories as pullbacks

For functors `L : A ⥤ T`, `R : B ⥤ T` and `G : B' ⥤ B`, the comma category `Comma L (G ⋙ R)` is the
strict pullback of `G` along the projection `Comma L R ⥤ B`. As the objects of these categories lie
in different universes in general, this is stated as the universal property for functors from a
category in any universes: a functor to `Comma L (G ⋙ R)` is determined by its composites with
`Comma.preRight L G R` and `Comma.snd L (G ⋙ R)`, and every compatible pair of functors comes from
one. The corresponding statements for (co)structured arrows are in
`TauCeti.CategoryTheory.Comma.StructuredArrow.Pullback`.

## Main results

* `CategoryTheory.Comma.functor_ext_of_comp_preRight` and
  `CategoryTheory.Comma.exists_comp_preRight_eq_and_comp_snd_eq`: uniqueness and existence of the
  functor to `Comma L (G ⋙ R)` with given composites.
-/

public section

namespace CategoryTheory.Comma

variable {J A B B' T : Type*} [Category* J] [Category* A] [Category* B] [Category* B'] [Category* T]
  {L : A ⥤ T} {G : B' ⥤ B} {R : B ⥤ T}

/-- The functor to a comma category with given components. -/
private def functorMk (F : J ⥤ A) (K : J ⥤ B) (α : F ⋙ L ⟶ K ⋙ R) : J ⥤ Comma L R where
  obj j := ⟨F.obj j, K.obj j, α.app j⟩
  map f := ⟨F.map f, K.map f, α.naturality f⟩

/-- Every functor to a comma category is given by its components. -/
private lemma exists_functorMk_eq (H : J ⥤ Comma L R) : ∃ F K α, functorMk F K α = H :=
  ⟨H ⋙ fst L R, H ⋙ snd L R, Functor.whiskerLeft H (natTrans L R), rfl⟩

/-- A functor to `Comma L (G ⋙ R)` is determined by its composites with the functors to `Comma L R`
and to `B'`. -/
theorem functor_ext_of_comp_preRight {H H' : J ⥤ Comma L (G ⋙ R)}
    (h : H ⋙ preRight L G R = H' ⋙ preRight L G R)
    (h' : H ⋙ snd L (G ⋙ R) = H' ⋙ snd L (G ⋙ R)) : H = H' := by
  obtain ⟨F, K, α, rfl⟩ := exists_functorMk_eq H
  obtain ⟨F', K', α', rfl⟩ := exists_functorMk_eq H'
  -- The components of `functorMk F K α` are `F` and `K` by definition.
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
  obtain ⟨F, K', α, rfl⟩ := exists_functorMk_eq H
  -- The second component of `functorMk F K' α` is `K'` by definition.
  obtain rfl : K' = K ⋙ G := h
  exact ⟨functorMk F K α, rfl, rfl⟩

end CategoryTheory.Comma
