/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The monoid of isomorphism classes of a monoidal category

A strong monoidal functor `F : C ⥤ D` induces the monoid homomorphism
`CategoryTheory.Skeleton.monoidHom F : Skeleton C →* Skeleton D` on monoids of isomorphism
classes, and a monoidal equivalence `e` induces the isomorphism
`CategoryTheory.Skeleton.mulEquiv e`. This file records their values on the class of an object.

For a braided monoidal category `C`, the units of `Skeleton C` are the classes of the objects with a
tensor inverse. This file constructs the unit given by an isomorphism `X ⊗ Y ≅ 𝟙_ C`. It is the
constructor for groups of isomorphism classes of invertible objects, such as Picard groups.

## Main definitions

* `CategoryTheory.Skeleton.mulEquivOfRank`: the isomorphism `Skeleton C ≃* Multiplicative ℕ` given
  by an additive rank which classifies the objects of `C`.
* `CategoryTheory.Skeleton.unitOfTensorIso`: the unit of `Skeleton C` given by `X ⊗ Y ≅ 𝟙_ C`.

## Main results

* `CategoryTheory.Skeleton.monoidHom_toSkeleton` and `CategoryTheory.Skeleton.mulEquiv_toSkeleton`:
  the values of `monoidHom F` and `mulEquiv e` on a class.
* `CategoryTheory.Skeleton.map_monoidHom_unitOfTensorIso`: the homomorphism of a monoidal functor
  sends the unit of an isomorphism to the unit of the image isomorphism.
* `CategoryTheory.Skeleton.exists_unitOfTensorIso_eq`: each unit arises from such an isomorphism.
* `CategoryTheory.Skeleton.unitOfTensorIso_eq_unitOfTensorIso_iff` and
  `CategoryTheory.Skeleton.unitOfTensorIso_eq_one_iff`: equality of units is isomorphism of objects.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Skeleton

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The monoid homomorphism induced by a monoidal functor sends the isomorphism class of `X` to
the isomorphism class of `F.obj X`. -/
@[simp]
lemma monoidHom_toSkeleton (F : C ⥤ D) [F.Monoidal] (X : C) :
    monoidHom F (toSkeleton X) = toSkeleton (F.obj X) :=
  F.mapSkeleton_obj_toSkeleton X

/-- The monoid isomorphism induced by a monoidal equivalence sends the isomorphism class of `X` to
the isomorphism class of `e.functor.obj X`. -/
@[simp]
lemma mulEquiv_toSkeleton (e : C ≌ D) [e.functor.Monoidal] (X : C) :
    mulEquiv e (toSkeleton X) = toSkeleton (e.functor.obj X) :=
  e.functor.mapSkeleton_obj_toSkeleton X

section Rank

variable (rank : C → ℕ) (std : ℕ → C)
  (rank_eq_of_iso : ∀ ⦃a b : C⦄, (a ≅ b) → rank a = rank b) (rank_std : ∀ n, rank (std n) = n)
  (nonempty_iso_std : ∀ a, Nonempty (a ≅ std (rank a)))
  (rank_tensorObj : ∀ a b : C, rank (a ⊗ b) = rank a + rank b)

/-- **Isomorphism classes counted by a rank.** Let `rank` be an isomorphism invariant of the objects
of `C` which is additive for the tensor product, and let `std n` be an object of rank `n` to which
every object of rank `n` is isomorphic. Then `rank` identifies the monoid of isomorphism classes
with `ℕ`. -/
noncomputable def mulEquivOfRank : Skeleton C ≃* Multiplicative ℕ where
  toFun := Quotient.lift (fun a ↦ .ofAdd (rank a))
    fun _ _ ⟨e⟩ ↦ congrArg Multiplicative.ofAdd (rank_eq_of_iso e)
  -- Below, the class of `a` in the quotient is `toSkeleton a` by definition, and the lift takes the
  -- value `.ofAdd (rank a)` on it.
  invFun n := toSkeleton (std n.toAdd)
  left_inv x := by
    induction x using Quotient.inductionOn with | h a => ?_
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨(nonempty_iso_std a).some.symm⟩
  right_inv n := rank_std n.toAdd
  map_mul' x y := by
    induction x using Quotient.inductionOn with | h a => ?_
    induction y using Quotient.inductionOn with | h b => ?_
    exact (congrArg _ (Skeleton.toSkeleton_tensorObj a b).symm).trans
      (congrArg Multiplicative.ofAdd (rank_tensorObj a b))

/-- The isomorphism `mulEquivOfRank` sends the class of an object to its rank. -/
@[simp]
theorem mulEquivOfRank_toSkeleton (a : C) :
    mulEquivOfRank rank std rank_eq_of_iso rank_std nonempty_iso_std rank_tensorObj
      (toSkeleton a) = .ofAdd (rank a) :=
  (rfl)

/-- The inverse of `mulEquivOfRank` sends `n` to the class of `std n`. -/
@[simp]
theorem mulEquivOfRank_symm_ofAdd (n : ℕ) :
    (mulEquivOfRank rank std rank_eq_of_iso rank_std nonempty_iso_std
      rank_tensorObj).symm (.ofAdd n) = toSkeleton (std n) :=
  (rfl)

end Rank

/-- Representatives of a unit of `Skeleton C` and of its inverse are tensor inverse to each
other. -/
theorem nonempty_out_tensor_out_inv_iso (L : (Skeleton C)ˣ) :
    Nonempty (L.val.out ⊗ (↑L⁻¹ : Skeleton C).out ≅ 𝟙_ C) := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← mul_eq, ← one_eq, Units.mul_inv]

section Braided

variable [BraidedCategory C] {X Y X' Y' : C}

/-- The unit of `Skeleton C` given by an object `X` with a tensor inverse `Y`. -/
noncomputable def unitOfTensorIso (e : X ⊗ Y ≅ 𝟙_ C) : (Skeleton C)ˣ :=
  Units.mkOfMulEqOne (toSkeleton X) (toSkeleton Y) <| by
    rw [← toSkeleton_tensorObj, one_eq, toSkeleton_eq_toSkeleton_iff]
    exact ⟨e⟩

/-- The value of `unitOfTensorIso e` is the class of the first tensor factor. -/
@[simp]
theorem val_unitOfTensorIso (e : X ⊗ Y ≅ 𝟙_ C) :
    (unitOfTensorIso e : Skeleton C) = toSkeleton X :=
  (rfl)

/-- The inverse of `unitOfTensorIso e` is the class of the second tensor factor. -/
@[simp]
theorem val_inv_unitOfTensorIso (e : X ⊗ Y ≅ 𝟙_ C) :
    (↑(unitOfTensorIso e)⁻¹ : Skeleton C) = toSkeleton Y :=
  (rfl)

/-- The homomorphism on units induced by a monoidal functor `F` sends the unit given by
`X ⊗ Y ≅ 𝟙_ C` to the unit given by the image isomorphism `F.obj X ⊗ F.obj Y ≅ 𝟙_ D`. -/
@[simp]
theorem map_monoidHom_unitOfTensorIso [BraidedCategory D] (F : C ⥤ D) [F.Monoidal]
    (e : X ⊗ Y ≅ 𝟙_ C) :
    Units.map (monoidHom F) (unitOfTensorIso e) =
      unitOfTensorIso
        (Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm) :=
  Units.ext <| by
    rw [Units.coe_map, val_unitOfTensorIso, val_unitOfTensorIso,
      monoidHom_toSkeleton]

/-- Each unit of `Skeleton C` is the class of an object with a tensor inverse. -/
theorem exists_unitOfTensorIso_eq (L : (Skeleton C)ˣ) :
    ∃ (X Y : C) (e : X ⊗ Y ≅ 𝟙_ C), unitOfTensorIso e = L :=
  ⟨_, _, (nonempty_out_tensor_out_inv_iso L).some,
    Units.ext <| (val_unitOfTensorIso _).trans (Quotient.out_eq _)⟩

/-- Two objects with tensor inverses give the same unit if and only if they are isomorphic. -/
theorem unitOfTensorIso_eq_unitOfTensorIso_iff (e : X ⊗ Y ≅ 𝟙_ C) (e' : X' ⊗ Y' ≅ 𝟙_ C) :
    unitOfTensorIso e = unitOfTensorIso e' ↔ Nonempty (X ≅ X') := by
  rw [Units.ext_iff, val_unitOfTensorIso, val_unitOfTensorIso, toSkeleton_eq_toSkeleton_iff]

/-- An object with a tensor inverse gives the unit `1` if and only if it is isomorphic to `𝟙_ C`. -/
theorem unitOfTensorIso_eq_one_iff (e : X ⊗ Y ≅ 𝟙_ C) :
    unitOfTensorIso e = 1 ↔ Nonempty (X ≅ 𝟙_ C) := by
  rw [Units.ext_iff, val_unitOfTensorIso, Units.val_one, one_eq, toSkeleton_eq_toSkeleton_iff]

end Braided

end CategoryTheory.Skeleton
