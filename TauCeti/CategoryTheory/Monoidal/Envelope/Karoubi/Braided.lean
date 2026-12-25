/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor

/-!
# The braiding on the idempotent completion

For a braided monoidal category `C`, the idempotent completion `Karoubi C` is braided: the
braiding of two formal direct factors is the braiding of `C`, composed with the idempotents. It is
symmetric when `C` is symmetric. The embedding `toKaroubi C` is braided, and the extensions of a
braided functor along idempotent completion are braided.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.instBraidedCategory` and
  `CategoryTheory.Idempotents.Karoubi.instSymmetricCategory`.
* `CategoryTheory.Idempotents.toKaroubiBraided`.
* `CategoryTheory.Idempotents.functorExtension₂Braided` and
  `CategoryTheory.Idempotents.functorExtensionBraided`.
-/

public section

namespace CategoryTheory.Idempotents

open MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

namespace Karoubi

/-- The idempotent completion of a braided category is braided. -/
instance instBraidedCategory : BraidedCategory (Karoubi C) where
  braiding P Q :=
    { hom := ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by simp⟩
      inv := ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }
  braiding_naturality_right P _ _ f := by ext; simp
  braiding_naturality_left f R := by ext; simp
  hexagon_forward P Q R := by
    ext
    dsimp
    simp only [Category.assoc]
    -- Both sides are the hexagon composite of `C`, followed by the idempotents.
    have h : (Q.p ⊗ₘ P.p ⊗ₘ R.p) ≫ Q.X ◁ (β_ P.X R.X).hom =
        Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) := by
      rw [tensorHom_comp_whiskerLeft, BraidedCategory.braiding_naturality,
        whiskerLeft_comp_tensorHom]
    simp only [associator_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom, Karoubi.idem]
    rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom, Category.assoc,
      associator_naturality_assoc, reassoc_of% h]
    simp only [tensorHom_comp_tensorHom, Karoubi.idem,
      BraidedCategory.hexagon_forward_assoc]
  hexagon_reverse P Q R := by
    ext
    dsimp
    simp only [Category.assoc]
    have h : ((P.p ⊗ₘ R.p) ⊗ₘ Q.p) ≫ (β_ P.X R.X).hom ▷ Q.X =
        (β_ P.X R.X).hom ▷ Q.X ≫ ((R.p ⊗ₘ P.p) ⊗ₘ Q.p) := by
      rw [tensorHom_comp_whiskerRight, BraidedCategory.braiding_naturality,
        whiskerRight_comp_tensorHom]
    simp only [associator_inv_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom, Karoubi.idem]
    rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom, Category.assoc,
      associator_inv_naturality_assoc, reassoc_of% h]
    simp only [tensorHom_comp_tensorHom, Karoubi.idem,
      BraidedCategory.hexagon_reverse_assoc]

/-- The underlying morphism of the braiding of `Karoubi C`: the braiding of `C`, followed by the
idempotents. -/
@[simp]
theorem braiding_hom_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) :=
  (rfl)

/-- The underlying morphism of the inverse braiding of `Karoubi C`: the inverse braiding of `C`,
followed by the idempotents. -/
@[simp]
theorem braiding_inv_f (P Q : Karoubi C) :
    (β_ P Q).inv.f = (β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p) :=
  (rfl)

/-- The idempotent completion of a symmetric category is symmetric. -/
instance instSymmetricCategory {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] : SymmetricCategory (Karoubi C) where
  symmetry P Q := by ext; simp

end Karoubi

/-- The embedding of a braided category into its idempotent completion is braided. -/
instance toKaroubiBraided : (toKaroubi C).Braided where
  toMonoidal := toKaroubiMonoidal
  braided X Y := by ext; simp

/-- The extension `Karoubi C ⥤ Karoubi D` of a braided functor is braided. -/
instance functorExtension₂Braided (F : C ⥤ D) [F.Braided] :
    ((functorExtension₂ C D).obj F).Braided where
  toMonoidal := functorExtension₂Monoidal F
  braided P Q := by
    apply Karoubi.hom_ext
    simp only [Karoubi.comp_f, functorExtension₂_obj_map_f, functorExtension₂_μ_f,
      Karoubi.braiding_hom_f, functorExtension₂_obj_obj_p, functorExtension₂_obj_obj_X]
    rw [Category.assoc, ← F.map_comp, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom, Karoubi.idem, Karoubi.idem, F.map_comp,
      Functor.LaxBraided.braided_assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
      ← F.map_comp, tensorHom_comp_tensorHom, Karoubi.idem, Karoubi.idem]

/-- The extension `Karoubi C ⥤ D` of a braided functor to an idempotent complete category is
braided. -/
noncomputable instance functorExtensionBraided [IsIdempotentComplete D] (F : C ⥤ D)
    [F.Braided] : ((functorExtension C D).obj F).Braided :=
  letI : (toKaroubiEquivalence D).functor.Braided :=
    inferInstanceAs (toKaroubi D).Braided
  letI := (toKaroubiEquivalence D).inverseBraided
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Braided

end CategoryTheory.Idempotents
