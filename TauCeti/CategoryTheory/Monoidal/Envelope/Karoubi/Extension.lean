/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Basic

/-!
# The monoidal extension of a functor to the idempotent completion

A functor `F : C ⥤ D` extends to the idempotent completions, `Karoubi C ⥤ Karoubi D`, and if `D` is
idempotent complete it extends to `Karoubi C ⥤ D` (Mathlib's
`CategoryTheory.Idempotents.functorExtension₂` and `CategoryTheory.Idempotents.functorExtension`).
If `F` is strong monoidal, then so are both extensions, for the monoidal structure
`CategoryTheory.Idempotents.Karoubi.instMonoidalCategory` on the idempotent completion. The unit and
the tensorator are those of `F`, composed with the idempotents.

## Main declarations

* `CategoryTheory.Idempotents.functorExtension₂Monoidal`: the extension to the idempotent
  completions is strong monoidal.
* `CategoryTheory.Idempotents.functorExtensionMonoidal`: the extension to an idempotent complete
  category is strong monoidal.
* `CategoryTheory.Idempotents.isMonoidal_toKaroubiEquivalence`: an idempotent complete monoidal
  category is monoidally equivalent to its idempotent completion.

The restrictions of the two extensions to the original category are the original functor, as
monoidal functors. The extension to an idempotent complete category `D`, followed by the equivalence
of `D` with its idempotent completion, is the extension to the idempotent completions, as a monoidal
functor.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Idempotents

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The unit of the extension. -/
private def extensionUnitIso :
    𝟙_ (Karoubi D) ≅ ((functorExtension₂ C D).obj F).obj (𝟙_ (Karoubi C)) where
  hom := ⟨Functor.LaxMonoidal.ε F, by simp⟩
  inv := ⟨Functor.OplaxMonoidal.η F, by simp⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The tensorator of the extension. -/
private def extensionTensorIso (P Q : Karoubi C) :
    ((functorExtension₂ C D).obj F).obj P ⊗ ((functorExtension₂ C D).obj F).obj Q ≅
      ((functorExtension₂ C D).obj F).obj (P ⊗ Q) where
  hom := ⟨Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p), by simp [← F.map_comp]⟩
  inv := ⟨F.map (P.p ⊗ₘ Q.p) ≫ Functor.OplaxMonoidal.δ F P.X Q.X, by simp [← F.map_comp_assoc]⟩
  hom_inv_id := by
    ext
    have h : Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) ≫
        Functor.OplaxMonoidal.δ F P.X Q.X = F.map P.p ⊗ₘ F.map Q.p := by
      rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    simpa [← F.map_comp_assoc] using h
  inv_hom_id := by
    ext
    simp [← F.map_comp]

/-- **The extension of a strong monoidal functor to the idempotent completions is strong
monoidal.** -/
@[no_expose]
instance functorExtension₂Monoidal : ((functorExtension₂ C D).obj F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := extensionUnitIso F
      μIso := extensionTensorIso F
      μIso_hom_natural_left := fun f Q ↦ by
        ext
        simp [extensionTensorIso, ← F.map_comp]
      μIso_hom_natural_right := fun P f ↦ by
        ext
        simp [extensionTensorIso, ← F.map_comp]
      associativity := fun P Q R ↦ by
        ext
        have h := Functor.LaxMonoidal.associativity F P.X Q.X R.X
        -- The idempotents slide to the right, where they merge.
        have h₁ : (Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p)) ⊗ₘ F.map R.p =
            Functor.LaxMonoidal.μ F P.X Q.X ▷ F.obj R.X ≫ (F.map (P.p ⊗ₘ Q.p) ⊗ₘ F.map R.p) :=
          (whiskerRight_comp_tensorHom _ _ _).symm
        have h₂ : (F.map P.p ⊗ₘ F.map Q.p ⊗ₘ F.map R.p) ≫
            (F.map P.p ⊗ₘ (Functor.LaxMonoidal.μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p))) =
              F.obj P.X ◁ Functor.LaxMonoidal.μ F Q.X R.X ≫
                (F.map P.p ⊗ₘ F.map (Q.p ⊗ₘ R.p)) := by
          simp [← F.map_comp, whiskerLeft_comp_tensorHom]
        have h₃ : F.map ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ F.map ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫
            F.map ((α_ P.X Q.X R.X).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p)) =
              F.map (α_ P.X Q.X R.X).hom ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) := by
          simp only [← F.map_comp, associator_naturality_assoc, tensorHom_comp_tensorHom,
            Karoubi.idem]
        have h₄ : F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) =
            F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) := by
          simp [← F.map_comp]
        simp only [extensionTensorIso, Karoubi.comp_f, Karoubi.whiskerRight_f,
          Karoubi.whiskerLeft_f, Karoubi.associator_hom_f, Karoubi.tensorObj_X,
          Karoubi.tensorObj_p, functorExtension₂_obj_obj_X, functorExtension₂_obj_obj_p,
          functorExtension₂_obj_map_f, Category.assoc, h₁, reassoc_of% h₂,
          Functor.LaxMonoidal.μ_natural_assoc, h₃, h₄, reassoc_of% h]
      left_unitality := fun P ↦ by
        ext
        have h : F.map P.p ≫ F.map P.p = F.map P.p := by simp [← F.map_comp]
        simp [extensionUnitIso, extensionTensorIso, tensorHom_def' (Functor.LaxMonoidal.ε F),
          Functor.LaxMonoidal.left_unitality, h]
      right_unitality := fun P ↦ by
        ext
        have h : F.map P.p ≫ F.map P.p = F.map P.p := by simp [← F.map_comp]
        simp [extensionUnitIso, extensionTensorIso, tensorHom_def _ (Functor.LaxMonoidal.ε F),
          Functor.LaxMonoidal.right_unitality, h] }

@[simp]
theorem functorExtension₂_ε_f :
    (Functor.LaxMonoidal.ε ((functorExtension₂ C D).obj F)).f = Functor.LaxMonoidal.ε F :=
  (rfl)

@[simp]
theorem functorExtension₂_η_f :
    (Functor.OplaxMonoidal.η ((functorExtension₂ C D).obj F)).f = Functor.OplaxMonoidal.η F :=
  (rfl)

@[simp]
theorem functorExtension₂_μ_f (P Q : Karoubi C) :
    (Functor.LaxMonoidal.μ ((functorExtension₂ C D).obj F) P Q).f =
      Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) :=
  (rfl)

@[simp]
theorem functorExtension₂_δ_f (P Q : Karoubi C) :
    (Functor.OplaxMonoidal.δ ((functorExtension₂ C D).obj F) P Q).f =
      F.map (P.p ⊗ₘ Q.p) ≫ Functor.OplaxMonoidal.δ F P.X Q.X :=
  (rfl)

/-- The restriction to `C` of the extension to the idempotent completions is `F`, as a monoidal
functor. -/
instance isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_app_hom :
    NatTrans.IsMonoidal (F₁ := toKaroubi C ⋙ (functorExtension₂ C D).obj F)
    (F₂ := F ⋙ toKaroubi D) ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F).hom where
  unit := by
    ext
    simp
  tensor X Y := by
    ext
    simp

section IsIdempotentComplete

variable [IsIdempotentComplete D]

/-- The functor `D ⥤ Karoubi D` of the equivalence `toKaroubiEquivalence D` is `toKaroubi D`, with
its strong monoidal structure `toKaroubiMonoidal`. -/
noncomputable instance toKaroubiEquivalenceFunctorMonoidal :
    (toKaroubiEquivalence D).functor.Monoidal :=
  inferInstanceAs (toKaroubi D).Monoidal

/-- The inverse of the equivalence `toKaroubiEquivalence D` is strong monoidal, with the structure
determined by the one on its functor. -/
noncomputable instance toKaroubiEquivalenceInverseMonoidal :
    (toKaroubiEquivalence D).inverse.Monoidal :=
  (toKaroubiEquivalence D).inverseMonoidal

/-- For an idempotent complete monoidal category `D`, the equivalence `toKaroubiEquivalence D` of
`D` with its idempotent completion is a monoidal equivalence. -/
instance isMonoidal_toKaroubiEquivalence : (toKaroubiEquivalence D).IsMonoidal :=
  inferInstanceAs (toKaroubiEquivalence D).toAdjunction.IsMonoidal

/-- **The extension of a strong monoidal functor to an idempotent complete category is strong
monoidal.** Its unit and tensorator are determined by those of the extension to the idempotent
completions, by `isMonoidal_functorExtensionCompToKaroubiIso_hom`. -/
@[no_expose]
noncomputable instance functorExtensionMonoidal : ((functorExtension C D).obj F).Monoidal :=
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Monoidal

/-- The extension to an idempotent complete category `D`, followed by the equivalence of `D` with
its idempotent completion, is the extension to the idempotent completions, as a monoidal
functor. -/
instance isMonoidal_functorExtensionCompToKaroubiIso_hom :
    NatTrans.IsMonoidal F.functorExtensionCompToKaroubiIso.hom := by
  have h : NatTrans.IsMonoidal
      ((Functor.associator ((functorExtension₂ C D).obj F) (toKaroubiEquivalence D).inverse
        (toKaroubiEquivalence D).functor).hom ≫
        Functor.whiskerLeft _ (toKaroubiEquivalence D).counitIso.hom ≫
          (Functor.rightUnitor _).hom) := inferInstance
  rw [Functor.functorExtensionCompToKaroubiIso_hom]
  exact h

/-- **The restriction to `C` of the extension to an idempotent complete category is `F`, as a
monoidal functor.** -/
instance isMonoidal_toKaroubiCompFunctorExtensionIso_hom :
    NatTrans.IsMonoidal F.toKaroubiCompFunctorExtensionIso.hom := by
  have h (i : toKaroubi C ⋙ (functorExtension₂ C D).obj F ⟶ F ⋙ (toKaroubiEquivalence D).functor)
      (_ : NatTrans.IsMonoidal i) : NatTrans.IsMonoidal
        ((Functor.associator _ _ _).inv ≫
          Functor.whiskerRight i (toKaroubiEquivalence D).inverse ≫
            (Functor.associator _ _ _).hom ≫
              Functor.whiskerLeft F (toKaroubiEquivalence D).unitIso.inv ≫ F.rightUnitor.hom) :=
    inferInstance
  rw [Functor.toKaroubiCompFunctorExtensionIso_hom]
  exact h _ (isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_app_hom F)

end IsIdempotentComplete

end CategoryTheory.Idempotents
