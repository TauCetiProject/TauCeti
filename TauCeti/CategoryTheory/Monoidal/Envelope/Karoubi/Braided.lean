/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor

/-!
# The braiding on the idempotent completion

For a braided monoidal category `C`, the idempotent completion `Karoubi C` is braided: the
braiding of two formal direct factors is the braiding of `C`, composed with the idempotents. It is
symmetric when `C` is symmetric. The embedding `toKaroubi C` is braided, and the extensions of a
lax braided or braided functor along idempotent completion are again lax braided or braided.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.instBraidedCategory` and
  `CategoryTheory.Idempotents.Karoubi.instSymmetricCategory`.
* `CategoryTheory.Idempotents.toKaroubiBraided`.
* `CategoryTheory.Idempotents.functorExtension₂LaxBraided` and
  `CategoryTheory.Idempotents.functorExtension₂Braided`: the extension `Karoubi C ⥤ Karoubi D`.
* `CategoryTheory.Idempotents.functorExtensionLaxBraided` and
  `CategoryTheory.Idempotents.functorExtensionBraided`: the extension `Karoubi C ⥤ D` when `D` is
  idempotent complete.
-/

public section

namespace CategoryTheory.Idempotents

open MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

namespace Karoubi

/-- The braiding of `Karoubi C`: the braiding of `C`, followed by the idempotents. -/
private def braidingIso (P Q : Karoubi C) : P ⊗ Q ≅ Q ⊗ P where
  hom := ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by simp⟩
  inv := ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by simp⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The first hexagon identity for `braidingIso`. -/
private theorem braidingIso_hexagon_forward (P Q R : Karoubi C) :
    (α_ P Q R).hom ≫ (braidingIso P (Q ⊗ R)).hom ≫ (α_ Q R P).hom =
      (braidingIso P Q).hom ▷ R ≫ (α_ Q P R).hom ≫ Q ◁ (braidingIso P R).hom := by
  ext
  dsimp [braidingIso]
  -- Split the whiskered braidings into a braiding of `C` and idempotents, and move the idempotents
  -- past the braidings. Both sides become the hexagon composite of `C`, then the idempotents.
  have h₁ : ((β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) ⊗ₘ R.p =
      (β_ P.X Q.X).hom ▷ R.X ≫ ((Q.p ⊗ₘ P.p) ⊗ₘ R.p) :=
    (whiskerRight_comp_tensorHom _ _ _).symm
  have h₂ : Q.p ⊗ₘ ((β_ P.X R.X).hom ≫ (R.p ⊗ₘ P.p)) =
      Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) :=
    (whiskerLeft_comp_tensorHom _ _ _).symm
  have h₃ : (Q.p ⊗ₘ P.p ⊗ₘ R.p) ≫ Q.X ◁ (β_ P.X R.X).hom =
      Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) := by
    rw [tensorHom_comp_whiskerLeft, BraidedCategory.braiding_naturality,
      whiskerLeft_comp_tensorHom]
  simp only [h₁, h₂, reassoc_of% h₃, Category.assoc, associator_naturality_assoc,
    BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Karoubi.idem,
    BraidedCategory.hexagon_forward_assoc]

/-- The idempotent completion of a braided category is braided. -/
@[no_expose]
instance instBraidedCategory : BraidedCategory (Karoubi C) where
  braiding := braidingIso
  braiding_naturality_right P _ _ f := by ext; simp [braidingIso]
  braiding_naturality_left f R := by ext; simp [braidingIso]
  hexagon_forward := braidingIso_hexagon_forward
  hexagon_reverse P Q R := by
    refine BraidedCategory.hexagon_reverse_of_inv braidingIso P Q R ?_
    -- By definition, `(braidingIso P Q).inv` is `(braidingIso Q P).hom` for the reverse braiding.
    let := reverseBraiding C
    exact braidingIso_hexagon_forward R P Q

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

/-- The extension `Karoubi C ⥤ Karoubi D` of a lax braided functor is lax braided. -/
instance functorExtension₂LaxBraided (F : C ⥤ D) [F.LaxBraided] :
    ((functorExtension₂ C D).obj F).LaxBraided where
  toLaxMonoidal := functorExtension₂LaxMonoidal F
  braided P Q := by
    -- On each side the idempotents move to the right and are absorbed there.
    have h₁ : F.map (P.p ⊗ₘ Q.p) ≫ F.map ((β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) =
        F.map (β_ P.X Q.X).hom ≫ F.map (Q.p ⊗ₘ P.p) := by
      simp only [← F.map_comp, BraidedCategory.braiding_naturality_assoc,
        tensorHom_comp_tensorHom, Karoubi.idem]
    have h₂ : (F.map Q.p ⊗ₘ F.map P.p) ≫ μ F Q.X P.X ≫ F.map (Q.p ⊗ₘ P.p) =
        μ F Q.X P.X ≫ F.map (Q.p ⊗ₘ P.p) := by
      simp only [μ_natural_assoc, ← F.map_comp, tensorHom_comp_tensorHom, Karoubi.idem]
    apply Karoubi.hom_ext
    simp only [Karoubi.comp_f, functorExtension₂_obj_map_f, functorExtension₂_μ_f,
      Karoubi.braiding_hom_f, functorExtension₂_obj_obj_p, functorExtension₂_obj_obj_X,
      Category.assoc, h₁, h₂, Functor.LaxBraided.braided_assoc]

/-- The extension `Karoubi C ⥤ Karoubi D` of a braided functor is braided. -/
instance functorExtension₂Braided (F : C ⥤ D) [F.Braided] :
    ((functorExtension₂ C D).obj F).Braided where
  toMonoidal := functorExtension₂Monoidal F
  braided := (functorExtension₂LaxBraided F).braided

/-- The extension `Karoubi C ⥤ D` of a lax braided functor to an idempotent complete category is
lax braided. -/
noncomputable instance functorExtensionLaxBraided [IsIdempotentComplete D] (F : C ⥤ D)
    [F.LaxBraided] : ((functorExtension C D).obj F).LaxBraided :=
  -- By definition, `(toKaroubiEquivalence D).functor` is `toKaroubi D`, and
  -- `(functorExtension C D).obj F` is the composite in the last line. The lax monoidal structure
  -- of this composite is `functorExtensionLaxMonoidal F`.
  letI : (toKaroubiEquivalence D).functor.Braided :=
    inferInstanceAs (toKaroubi D).Braided
  letI := (toKaroubiEquivalence D).inverseBraided
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).LaxBraided

/-- The extension `Karoubi C ⥤ D` of a braided functor to an idempotent complete category is
braided. -/
noncomputable instance functorExtensionBraided [IsIdempotentComplete D] (F : C ⥤ D)
    [F.Braided] : ((functorExtension C D).obj F).Braided where
  toMonoidal := functorExtensionMonoidal F
  braided := (functorExtensionLaxBraided F).braided

end CategoryTheory.Idempotents
