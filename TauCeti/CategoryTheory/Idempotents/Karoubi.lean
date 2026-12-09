/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Limits and biproducts in the idempotent completion

* The embedding `toKaroubi` preserves all limits and colimits.
* `CategoryTheory.Idempotents.Karoubi.retractClosure_essImage_toKaroubi_eq_top`: every object of
  `Karoubi C` is a retract of an object of `C`.
* `CategoryTheory.Idempotents.Karoubi.retract_i_eq_decompId_i` and
  `CategoryTheory.Idempotents.Karoubi.retract_r_eq_decompId_p`: the canonical retract of `P` onto
  `(toKaroubi C).obj P.X` has maps `P.decompId_i` and `P.decompId_p`.
* `HasZeroObject (Karoubi C)` when `HasZeroObject C` (for any category `C`) or when `C` is a
  nonempty preadditive category.
* `HasBinaryBiproduct P Q` (when `HasBinaryBiproduct P.X Q.X`), `HasBinaryBiproducts (Karoubi C)`
  (when `HasBinaryBiproducts C`), and `HasFiniteBiproducts (Karoubi C)` (when `Nonempty C` and
  `HasBinaryBiproducts C`) for a preadditive category `C`.
-/

public section

namespace CategoryTheory

open Limits Idempotents

universe w w'

variable {C : Type*} [Category* C]

namespace Idempotents

section Limits

/-- The embedding `toKaroubi` preserves all limits. -/
instance {J : Type*} [Category* J] (K : J ⥤ C) : PreservesLimit K (toKaroubi C) where
  preserves {c} hc := ⟨{
    lift s := ⟨hc.lift ⟨s.pt.X,
        { app j := (s.π.app j).f
          naturality j j' f := by simpa using (congrArg Karoubi.Hom.f (s.w f)).symm }⟩,
      -- The lift is compatible with the idempotent of `s.pt` by uniqueness.
      by simpa using hc.hom_ext fun j ↦ by simp⟩
    fac s j := by
      ext
      simp
    uniq s m hm := by
      ext
      exact hc.hom_ext fun j ↦ by simpa using congrArg Karoubi.Hom.f (hm j) }⟩

/-- The embedding `toKaroubi` preserves all colimits. -/
instance {J : Type*} [Category* J] (K : J ⥤ C) : PreservesColimit K (toKaroubi C) where
  preserves {c} hc := ⟨{
    desc s := ⟨hc.desc ⟨s.pt.X,
        { app j := (s.ι.app j).f
          naturality j j' f := by simpa using congrArg Karoubi.Hom.f (s.w f) }⟩,
      -- The descent is compatible with the idempotent of `s.pt` by uniqueness.
      by simpa using hc.hom_ext fun j ↦ by simp⟩
    fac s j := by
      ext
      simp
    uniq s m hm := by
      ext
      exact hc.hom_ext fun j ↦ by simpa using congrArg Karoubi.Hom.f (hm j) }⟩

instance {J : Type*} [Category* J] : PreservesLimitsOfShape J (toKaroubi C) where

instance {J : Type*} [Category* J] : PreservesColimitsOfShape J (toKaroubi C) where

instance : PreservesLimitsOfSize.{w, w'} (toKaroubi C) where

instance : PreservesColimitsOfSize.{w, w'} (toKaroubi C) where

end Limits

namespace Karoubi

/-- The inclusion of the canonical retract is the Karoubi decomposition inclusion. -/
@[simp]
theorem retract_i_eq_decompId_i (P : Karoubi C) : P.retract.i = P.decompId_i :=
  rfl

/-- The projection of the canonical retract is the Karoubi decomposition projection. -/
@[simp]
theorem retract_r_eq_decompId_p (P : Karoubi C) : P.retract.r = P.decompId_p :=
  rfl

/-- Every object of the idempotent completion is a retract of an object of `C`: the object
`(X, p)` is a retract of `X`. -/
theorem retractClosure_essImage_toKaroubi_eq_top :
    (toKaroubi C).essImage.retractClosure = ⊤ :=
  top_le_iff.1 fun P _ ↦ ⟨_, (toKaroubi C).obj_mem_essImage P.X, ⟨P.retract⟩⟩

/-- The idempotent completion of a category with a zero object has a zero object. -/
instance [HasZeroObject C] : HasZeroObject (Karoubi C) := by
  obtain ⟨Z, hZ⟩ := ‹HasZeroObject C›
  exact ⟨⟨(toKaroubi C).obj Z,
    ⟨fun P ↦ ⟨⟨⟨hZ.to_ P.X, hZ.eq_of_src _ _⟩⟩, fun _ ↦ by ext; exact hZ.eq_of_src _ _⟩,
     fun P ↦ ⟨⟨⟨hZ.from_ P.X, hZ.eq_of_tgt _ _⟩⟩, fun _ ↦ by ext; exact hZ.eq_of_tgt _ _⟩⟩⟩⟩

section Biproducts

variable [Preadditive C]

/-- The idempotent completion of a nonempty preadditive category has a zero object: for any
object `X : C`, the formal direct factor `(X, 0)` is a zero object. -/
instance [Nonempty C] : HasZeroObject (Karoubi C) :=
  let ⟨X⟩ := ‹Nonempty C›
  ⟨⟨⟨X, 0, by simp⟩, (IsZero.iff_id_eq_zero _).mpr (by ext; simp)⟩⟩

/-- Two objects of `Karoubi C` have a binary biproduct whenever their underlying objects in `C`
do. -/
instance {P Q : Karoubi C} [HasBinaryBiproduct P.X Q.X] : HasBinaryBiproduct P Q :=
  hasBinaryBiproduct_of_total
    { pt := ⟨P.X ⊞ Q.X, biprod.map P.p Q.p, by ext <;> simp⟩
      fst := ⟨biprod.fst ≫ P.p, by simp⟩
      snd := ⟨biprod.snd ≫ Q.p, by simp⟩
      inl := ⟨P.p ≫ biprod.inl, by simp⟩
      inr := ⟨Q.p ≫ biprod.inr, by simp⟩
      inl_fst := by ext; simp
      inl_snd := by ext; simp
      inr_fst := by ext; simp
      inr_snd := by ext; simp }
    (by ext <;> simp)

/-- The idempotent completion of a preadditive category with binary biproducts has binary
biproducts. -/
instance [HasBinaryBiproducts C] : HasBinaryBiproducts (Karoubi C) where
  has_binary_biproduct _ _ := inferInstance

/-- The idempotent completion of a nonempty preadditive category with binary biproducts has
finite biproducts. -/
instance [Nonempty C] [HasBinaryBiproducts C] : HasFiniteBiproducts (Karoubi C) :=
  have : HasFiniteProducts (Karoubi C) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

end Biproducts

end Karoubi

end Idempotents

end CategoryTheory
