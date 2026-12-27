/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiadong Han
-/
module

public import TauCeti.CategoryTheory.GradedObject.FiniteSupport.Basic

/-!
# Character shifts on graded objects

For a split torus with character group `M`, the character of weight `m` shifts a graded
object `X` to the object with component `X (n - m)` in degree `n`. Thus a nonzero component
in degree `d` moves to degree `d + m`. We give the unit and composition isomorphisms and
compute the support.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, IX.2, p. 321,
  for the Hecke action.
* Mathlib, `CategoryTheory.GradedObject`, for pullback and the integer shift.
-/

public section

open CategoryTheory

namespace CategoryTheory.GradedObject

variable {M C : Type*} [AddCommGroup M] [Category* C]

/-- Pullback along subtraction of the character weight. -/
-- The map formula compares morphisms with reindexed sources and targets. Its type needs
-- the component objects to agree definitionally, as in Mathlib `GradedObject.comap`.
abbrev characterShift (C : Type*) [Category* C] (m : M) : GradedObject M C ⥤ GradedObject M C :=
  comap C (· - m)

/-- The component in degree `n` comes from degree `n - m`. -/
@[simp]
lemma characterShift_obj_apply (m : M) (X : GradedObject M C) (n : M) :
    (characterShift C m).obj X n = X (n - m) := (rfl)

/-- The map in degree `n` is the original map in degree `n - m`. -/
@[simp]
lemma characterShift_map_apply (m : M) {X Y : GradedObject M C} (f : X ⟶ Y) (n : M) :
    (characterShift C m).map f n = f (n - m) := (rfl)

/-- The zero weight acts by the identity. -/
def characterShiftZero (C : Type*) [Category* C] (M : Type*) [AddCommGroup M] :
    characterShift C (0 : M) ≅ 𝟭 (GradedObject M C) :=
  comapEq C (g := id) (funext sub_zero) ≪≫ Pi.comapId M (fun _ ↦ C)

/-- Acting first by `m` and then by `k` shifts by the sum of the weights. -/
def characterShiftAdd (C : Type*) [Category* C] (m k : M) :
    characterShift C m ⋙ characterShift C k ≅ characterShift C (m + k) :=
  Pi.comapComp (fun _ ↦ C) (· - k) (· - m) ≪≫
    comapEq C (by funext n; dsimp only [Function.comp_apply]; rw [sub_sub, add_comm])

/-- The support is translated by the weight of the character. -/
lemma support_characterShift (m : M) (X : GradedObject M C) :
    ((characterShift C m).obj X).support = (· + m) '' X.support := by
  ext n
  rw [mem_support, characterShift_obj_apply, ← mem_support]
  constructor
  · exact fun h ↦ ⟨n - m, h, sub_add_cancel n m⟩
  · rintro ⟨d, hd, rfl⟩
    rwa [add_sub_cancel_right]

end CategoryTheory.GradedObject
