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

The restrictions of the two extensions to the original category are the original functor, as
monoidal functors.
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
        have h1 : (Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p)) ⊗ₘ F.map R.p =
            Functor.LaxMonoidal.μ F P.X Q.X ▷ F.obj R.X ≫ (F.map (P.p ⊗ₘ Q.p) ⊗ₘ F.map R.p) := by
          rw [whiskerRight_comp_tensorHom]
        have h2 : F.map P.p ⊗ₘ (Functor.LaxMonoidal.μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p)) =
            F.obj P.X ◁ Functor.LaxMonoidal.μ F Q.X R.X ≫ (F.map P.p ⊗ₘ F.map (Q.p ⊗ₘ R.p)) := by
          rw [whiskerLeft_comp_tensorHom]
        -- Move every idempotent to the right, where they merge.
        change ((Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p)) ⊗ₘ F.map R.p) ≫
            (Functor.LaxMonoidal.μ F (P.X ⊗ Q.X) R.X ≫ F.map ((P.p ⊗ₘ Q.p) ⊗ₘ R.p)) ≫
              F.map ((α_ P.X Q.X R.X).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p)) =
          ((α_ (F.obj P.X) (F.obj Q.X) (F.obj R.X)).hom ≫
            (F.map P.p ⊗ₘ F.map Q.p ⊗ₘ F.map R.p)) ≫
              (F.map P.p ⊗ₘ (Functor.LaxMonoidal.μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p))) ≫
                Functor.LaxMonoidal.μ F P.X (Q.X ⊗ R.X) ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p)
        have h3 : (F.map P.p ⊗ₘ F.map Q.p ⊗ₘ F.map R.p) ≫
            (F.map P.p ⊗ₘ (Functor.LaxMonoidal.μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p))) =
              F.map P.p ⊗ₘ (Functor.LaxMonoidal.μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p)) := by
          rw [tensorHom_comp_tensorHom, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp,
            ← F.map_comp, tensorHom_comp_tensorHom, P.idem, Q.idem, R.idem]
        simp only [Category.assoc]
        rw [reassoc_of% h3, h1, h2]
        simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp]
        rw [← reassoc_of% h, ← F.map_comp]
        congr 3
        simp
      left_unitality := fun P ↦ by
        ext
        have h := Functor.LaxMonoidal.left_unitality F P.X
        change (λ_ (F.obj P.X)).hom ≫ F.map P.p = (Functor.LaxMonoidal.ε F ⊗ₘ F.map P.p) ≫
          (Functor.LaxMonoidal.μ F (𝟙_ C) P.X ≫ F.map (𝟙 (𝟙_ C) ⊗ₘ P.p)) ≫
            F.map ((λ_ P.X).hom ≫ P.p)
        rw [tensorHom_def, Category.assoc, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, h]
        simp only [Category.assoc, ← F.map_comp]
        congr 3
        simp
      right_unitality := fun P ↦ by
        ext
        have h := Functor.LaxMonoidal.right_unitality F P.X
        change (ρ_ (F.obj P.X)).hom ≫ F.map P.p = (F.map P.p ⊗ₘ Functor.LaxMonoidal.ε F) ≫
          (Functor.LaxMonoidal.μ F P.X (𝟙_ C) ≫ F.map (P.p ⊗ₘ 𝟙 (𝟙_ C))) ≫
            F.map ((ρ_ P.X).hom ≫ P.p)
        rw [tensorHom_def', Category.assoc, Category.assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc, h]
        simp only [Category.assoc, ← F.map_comp]
        congr 3
        simp }

@[simp]
theorem functorExtension₂_ε_f :
    (Functor.LaxMonoidal.ε ((functorExtension₂ C D).obj F)).f = Functor.LaxMonoidal.ε F :=
  (rfl)

@[simp]
theorem functorExtension₂_μ_f (P Q : Karoubi C) :
    (Functor.LaxMonoidal.μ ((functorExtension₂ C D).obj F) P Q).f =
      Functor.LaxMonoidal.μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) :=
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

/-- Restricting to `C`, followed by the inverse of a monoidal equivalence, is monoidal. -/
private theorem isMonoidal_restriction {C' D' : Type*} [Category* C'] [Category* D']
    [MonoidalCategory C'] [MonoidalCategory D'] (E : D ≌ D') [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal] (J : C ⥤ C') [J.Monoidal] (G : C' ⥤ D') [G.Monoidal]
    (i : J ⋙ G ⟶ F ⋙ E.functor) (_ : NatTrans.IsMonoidal i) :
    NatTrans.IsMonoidal ((Functor.associator J G E.inverse).inv ≫
      Functor.whiskerRight i E.inverse ≫ (Functor.associator F E.functor E.inverse).hom ≫
        Functor.whiskerLeft F E.unitIso.inv ≫ F.rightUnitor.hom) := by
  have h1 : NatTrans.IsMonoidal E.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal E.unit)
  have h2 : NatTrans.IsMonoidal E.unitIso.inv := inferInstance
  infer_instance

section IsIdempotentComplete

variable [IsIdempotentComplete D]

noncomputable instance toKaroubiEquivalenceFunctorMonoidal :
    (toKaroubiEquivalence D).functor.Monoidal :=
  inferInstanceAs (toKaroubi D).Monoidal

noncomputable instance toKaroubiEquivalenceInverseMonoidal :
    (toKaroubiEquivalence D).inverse.Monoidal :=
  (toKaroubiEquivalence D).inverseMonoidal

instance : (toKaroubiEquivalence D).IsMonoidal :=
  inferInstanceAs (toKaroubiEquivalence D).toAdjunction.IsMonoidal

/-- **The extension of a strong monoidal functor to an idempotent complete category is strong
monoidal.** -/
noncomputable instance functorExtensionMonoidal : ((functorExtension C D).obj F).Monoidal :=
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Monoidal

/-- **The restriction to `C` of the extension to an idempotent complete category is `F`, as a
monoidal functor.** -/
instance : NatTrans.IsMonoidal F.toKaroubiCompFunctorExtensionIso.hom := by
  rw [Functor.toKaroubiCompFunctorExtensionIso_hom]
  exact isMonoidal_restriction F (toKaroubiEquivalence D) (toKaroubi C)
    ((functorExtension₂ C D).obj F)
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F).hom
    (isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_app_hom F)

end IsIdempotentComplete

end CategoryTheory.Idempotents
