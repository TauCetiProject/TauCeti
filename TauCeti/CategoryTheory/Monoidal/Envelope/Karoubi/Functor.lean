/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Basic
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Extending monoidal functors to the idempotent completion

Let `C` and `D` be monoidal categories. A lax monoidal, oplax monoidal or strong monoidal functor
`F : C ⥤ D` extends to a functor `Karoubi C ⥤ Karoubi D`, `(X, p) ↦ (F X, F p)`, of the same kind.
Its tensorator is that of `F`, composed with the image of the idempotent. When `D` is idempotent
complete, the extension `(functorExtension C D).obj F : Karoubi C ⥤ D`, which sends `(X, p)` to
the image of `F p`, is again of the same kind, and it restricts to `F` as a lax monoidal functor.

A monoidal natural transformation between the restrictions to `C` of two lax monoidal functors on
`Karoubi C` lifts to a unique natural transformation, and the lift is monoidal. Therefore the
extension of a lax monoidal functor is unique up to a unique monoidal isomorphism, and restriction
to `C` is an equivalence from the strong monoidal functors `Karoubi C ⥤ D` to the strong monoidal
functors `C ⥤ D`. No additivity is needed.

This lets one construct monoidal functors out of an idempotent completion, such as a category of
Temperley-Lieb type, from their values on the original category.

## Main declarations

* `CategoryTheory.Idempotents.functorExtension₂LaxMonoidal`, `functorExtension₂OplaxMonoidal` and
  `functorExtension₂Monoidal`: the structures on `(functorExtension₂ C D).obj F`.
* `CategoryTheory.Idempotents.functorExtensionLaxMonoidal`, `functorExtensionOplaxMonoidal` and
  `functorExtensionMonoidal`: the structures on `(functorExtension C D).obj F`.
* `CategoryTheory.Functor.isMonoidal_toKaroubiCompFunctorExtensionIso_hom`: the restriction of the
  extension is isomorphic to `F` as a lax monoidal functor.
* `CategoryTheory.Idempotents.isMonoidal_whiskerLeft_toKaroubi_iff`: a natural transformation on
  `Karoubi C` is monoidal exactly when its restriction to `C` is.
* `CategoryTheory.Idempotents.existsUnique_isMonoidal_iso_functorExtension`: the uniqueness of the
  extension.
* `TauCeti.MonoidalFunctor.isEquivalence_whiskeringLeft_toKaroubi`: restriction to `C` is an
  equivalence of categories of strong monoidal functors.
-/

public section

namespace CategoryTheory

open MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace Idempotents

/-! ### The extension to `Karoubi D` -/

section Extension₂

variable (F : C ⥤ D)

/-- The extension `Karoubi C ⥤ Karoubi D` of a lax monoidal functor is lax monoidal. Its
tensorator is that of `F`, composed with the image of the idempotent. -/
instance functorExtension₂LaxMonoidal [F.LaxMonoidal] :
    ((functorExtension₂ C D).obj F).LaxMonoidal where
  ε := ⟨ε F, by simp⟩
  μ P Q := ⟨μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p), by simp [← Functor.map_comp]⟩
  μ_natural_left _ _ := by ext; simp [← Functor.map_comp]
  μ_natural_right _ _ := by ext; simp [← Functor.map_comp]
  associativity P Q R := by
    suffices (μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) ⊗ₘ F.map R.p) ≫ μ F (P.X ⊗ Q.X) R.X ≫
        F.map ((α_ P.X Q.X R.X).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p)) =
        (α_ _ _ _).hom ≫ (F.map P.p ⊗ₘ μ F Q.X R.X ≫ F.map (Q.p ⊗ₘ R.p)) ≫
          μ F P.X (Q.X ⊗ R.X) ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) by
      ext
      simpa [← Functor.map_comp] using this
    have h₁ : F.map ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ F.map ((α_ _ _ _).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p)) =
        F.map (α_ _ _ _).hom ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) := by
      simp [← Functor.map_comp]
    have h₂ : F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) ≫ F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) =
        F.map (P.p ⊗ₘ Q.p ⊗ₘ R.p) := by
      simp [← Functor.map_comp]
    rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom]
    simp only [Category.assoc, μ_natural_assoc, h₁, h₂, LaxMonoidal.associativity_assoc]
  left_unitality P := by
    ext
    simp [tensorHom_def (ε F), ← Functor.map_comp]
  right_unitality P := by
    ext
    simp [tensorHom_def' _ (ε F), ← Functor.map_comp]

/-- The extension `Karoubi C ⥤ Karoubi D` of an oplax monoidal functor is oplax monoidal. Its
cotensorator is that of `F`, composed with the image of the idempotent. -/
instance functorExtension₂OplaxMonoidal [F.OplaxMonoidal] :
    ((functorExtension₂ C D).obj F).OplaxMonoidal where
  η := ⟨η F, by simp⟩
  δ P Q := ⟨F.map (P.p ⊗ₘ Q.p) ≫ δ F P.X Q.X, by
    simp [← Functor.map_comp_assoc, -Functor.map_comp]⟩
  δ_natural_left _ _ := by ext; simp [← Functor.map_comp_assoc, -Functor.map_comp]
  δ_natural_right _ _ := by ext; simp [← Functor.map_comp_assoc, -Functor.map_comp]
  oplax_associativity P Q R := by
    suffices F.map ((α_ _ _ _).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p) ≫ (α_ _ _ _).inv) ≫
        δ F (P.X ⊗ Q.X) R.X ≫ (F.map (P.p ⊗ₘ Q.p) ≫ δ F P.X Q.X ⊗ₘ F.map R.p) ≫
          (α_ _ _ _).hom ≫ (F.map P.p ⊗ₘ F.map Q.p ⊗ₘ F.map R.p) =
        F.map ((α_ _ _ _).hom ≫ (P.p ⊗ₘ Q.p ⊗ₘ R.p)) ≫ δ F P.X (Q.X ⊗ R.X) ≫
          (F.map P.p ⊗ₘ F.map (Q.p ⊗ₘ R.p) ≫ δ F Q.X R.X) by
      ext
      simpa [← Functor.map_comp_assoc, -Functor.map_comp] using this
    rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.assoc, δ_natural]
    simp only [← F.map_comp, ← F.map_comp_assoc, tensorHom_comp_tensorHom, Karoubi.idem]
    rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc, δ_natural_assoc, OplaxMonoidal.oplax_associativity]
    simp [← Functor.map_comp_assoc, -Functor.map_comp]
  oplax_left_unitality P := by
    ext
    simp [tensorHom_def' (η F), ← Functor.map_comp_assoc, -Functor.map_comp]
  oplax_right_unitality P := by
    ext
    simp [tensorHom_def _ (η F), ← Functor.map_comp_assoc, -Functor.map_comp]

@[simp]
theorem functorExtension₂_ε_f [F.LaxMonoidal] :
    (ε ((functorExtension₂ C D).obj F)).f = ε F :=
  (rfl)

@[simp]
theorem functorExtension₂_μ_f [F.LaxMonoidal] (P Q : Karoubi C) :
    (μ ((functorExtension₂ C D).obj F) P Q).f = μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) :=
  (rfl)

@[simp]
theorem functorExtension₂_η_f [F.OplaxMonoidal] :
    (η ((functorExtension₂ C D).obj F)).f = η F :=
  (rfl)

@[simp]
theorem functorExtension₂_δ_f [F.OplaxMonoidal] (P Q : Karoubi C) :
    (δ ((functorExtension₂ C D).obj F) P Q).f = F.map (P.p ⊗ₘ Q.p) ≫ δ F P.X Q.X :=
  (rfl)

/-- The extension `Karoubi C ⥤ Karoubi D` of a strong monoidal functor is strong monoidal. -/
instance functorExtension₂Monoidal [F.Monoidal] : ((functorExtension₂ C D).obj F).Monoidal where
  ε_η := by ext; simp
  η_ε := by ext; simp
  μ_δ P Q := by
    suffices μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) ≫ δ F P.X Q.X = F.map P.p ⊗ₘ F.map Q.p by
      ext
      simpa [← Functor.map_comp_assoc, -Functor.map_comp] using this
    rw [← OplaxMonoidal.δ_natural, Monoidal.μ_δ_assoc]
  δ_μ P Q := by ext; simp [← Functor.map_comp]

/-- The extension `Karoubi C ⥤ Karoubi D` of `F` restricts to `F ⋙ toKaroubi D` as a lax monoidal
functor. -/
instance isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_hom_app [F.LaxMonoidal] :
    NatTrans.IsMonoidal (F₁ := toKaroubi C ⋙ (functorExtension₂ C D).obj F)
      (F₂ := F ⋙ toKaroubi D)
      ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).hom.app F) where
  unit := by ext; simp
  tensor X Y := by ext; simp

end Extension₂

/-! ### The extension to an idempotent complete category -/

section Extension

variable [IsIdempotentComplete D] (F : C ⥤ D)

variable (D) in
/-- For `D` idempotent complete, the equivalence `D ≌ Karoubi D` is strong monoidal. -/
instance toKaroubiEquivalenceFunctorMonoidal : (toKaroubiEquivalence D).functor.Monoidal :=
  inferInstanceAs (toKaroubi D).Monoidal

variable (D) in
/-- For `D` idempotent complete, the equivalence `Karoubi D ≌ D` is strong monoidal. -/
noncomputable instance toKaroubiEquivalenceInverseMonoidal :
    (toKaroubiEquivalence D).inverse.Monoidal :=
  (toKaroubiEquivalence D).inverseMonoidal

instance : (toKaroubiEquivalence D).IsMonoidal :=
  inferInstanceAs (letI := (toKaroubiEquivalence D).inverseMonoidal
    (toKaroubiEquivalence D).IsMonoidal)

/-! By definition, `(functorExtension C D).obj F` is the composite of
`(functorExtension₂ C D).obj F` and `(toKaroubiEquivalence D).inverse`. So it has the monoidal
structures of the composite. -/

/-- The extension `Karoubi C ⥤ D` of a lax monoidal functor is lax monoidal. -/
noncomputable instance functorExtensionLaxMonoidal [F.LaxMonoidal] :
    ((functorExtension C D).obj F).LaxMonoidal :=
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).LaxMonoidal

/-- The extension `Karoubi C ⥤ D` of an oplax monoidal functor is oplax monoidal. -/
noncomputable instance functorExtensionOplaxMonoidal [F.OplaxMonoidal] :
    ((functorExtension C D).obj F).OplaxMonoidal :=
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).OplaxMonoidal

/-- The extension `Karoubi C ⥤ D` of a strong monoidal functor is strong monoidal. -/
noncomputable instance functorExtensionMonoidal [F.Monoidal] :
    ((functorExtension C D).obj F).Monoidal :=
  inferInstanceAs ((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Monoidal

theorem functorExtension_ε [F.LaxMonoidal] :
    ε ((functorExtension C D).obj F) = ε (toKaroubiEquivalence D).inverse ≫
      (toKaroubiEquivalence D).inverse.map (ε ((functorExtension₂ C D).obj F)) :=
  (rfl)

theorem functorExtension_μ [F.LaxMonoidal] (P Q : Karoubi C) :
    μ ((functorExtension C D).obj F) P Q = μ (toKaroubiEquivalence D).inverse _ _ ≫
      (toKaroubiEquivalence D).inverse.map (μ ((functorExtension₂ C D).obj F) P Q) :=
  (rfl)

theorem functorExtension_η [F.OplaxMonoidal] :
    η ((functorExtension C D).obj F) =
      (toKaroubiEquivalence D).inverse.map (η ((functorExtension₂ C D).obj F)) ≫
        η (toKaroubiEquivalence D).inverse :=
  (rfl)

theorem functorExtension_δ [F.OplaxMonoidal] (P Q : Karoubi C) :
    δ ((functorExtension C D).obj F) P Q =
      (toKaroubiEquivalence D).inverse.map (δ ((functorExtension₂ C D).obj F) P Q) ≫
        δ (toKaroubiEquivalence D).inverse _ _ :=
  (rfl)

end Extension

/-! ### Monoidal transformations on `Karoubi C` -/

section Transformations

variable {F G : Karoubi C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]

/-- A natural transformation between lax monoidal functors on `Karoubi C` is monoidal exactly when
its restriction to `C` is monoidal. -/
theorem isMonoidal_whiskerLeft_toKaroubi_iff (τ : F ⟶ G) :
    NatTrans.IsMonoidal (whiskerLeft (toKaroubi C) τ) ↔ NatTrans.IsMonoidal τ := by
  refine ⟨fun _ ↦ ⟨?_, fun P Q ↦ ?_⟩, fun _ ↦ inferInstance⟩
  · have h := NatTrans.IsMonoidal.unit (τ := whiskerLeft (toKaroubi C) τ)
    simp only [comp_ε, whiskerLeft_app, Category.assoc] at h
    rw [τ.naturality, ← Category.assoc] at h
    exact (cancel_mono _).mp h
  · have h' := NatTrans.IsMonoidal.tensor (τ := whiskerLeft (toKaroubi C) τ) P.X Q.X
    simp only [comp_μ, whiskerLeft_app, Category.assoc] at h'
    rw [τ.naturality, ← Category.assoc, ← Category.assoc] at h'
    have h : μ F (P.X : Karoubi C) (Q.X : Karoubi C) ≫ τ.app _ =
        (τ.app (P.X : Karoubi C) ⊗ₘ τ.app (Q.X : Karoubi C)) ≫ μ G _ _ := (cancel_mono _).mp h'
    -- `P` and `Q` are retracts of objects of `C`, so the projections are split epimorphisms.
    have : IsSplitEpi (F.map P.decompId_p ⊗ₘ F.map Q.decompId_p) :=
      .mk' ⟨F.map P.decompId_i ⊗ₘ F.map Q.decompId_i, by
        simp only [tensorHom_comp_tensorHom, ← F.map_comp, ← Karoubi.decompId, F.map_id,
          id_tensorHom_id]⟩
    rw [← cancel_epi (F.map P.decompId_p ⊗ₘ F.map Q.decompId_p), μ_natural_assoc, τ.naturality,
      reassoc_of% h, ← μ_natural, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      τ.naturality, τ.naturality]

/-- A monoidal transformation between the restrictions to `C` lifts to a unique transformation of
functors on `Karoubi C`, and the lift is monoidal. -/
theorem existsUnique_isMonoidal_whiskerLeft_toKaroubi_eq
    (σ : toKaroubi C ⋙ F ⟶ toKaroubi C ⋙ G) [NatTrans.IsMonoidal σ] :
    ∃! τ : F ⟶ G, NatTrans.IsMonoidal τ ∧ whiskerLeft (toKaroubi C) τ = σ := by
  let hf := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := D)
  have e : whiskerLeft (toKaroubi C) (hf.preimage σ) = σ := hf.map_preimage σ
  exact ⟨hf.preimage σ, ⟨(isMonoidal_whiskerLeft_toKaroubi_iff _).1 (by rwa [e]), e⟩,
    fun τ h ↦ hf.map_injective (h.2.trans e.symm)⟩

/-- A monoidal isomorphism between the restrictions to `C` lifts to a unique isomorphism of
functors on `Karoubi C`, and the lift is monoidal. -/
theorem existsUnique_isMonoidal_isoWhiskerLeft_toKaroubi_eq
    (σ : toKaroubi C ⋙ F ≅ toKaroubi C ⋙ G) [NatTrans.IsMonoidal σ.hom] :
    ∃! τ : F ≅ G, NatTrans.IsMonoidal τ.hom ∧ isoWhiskerLeft (toKaroubi C) τ = σ := by
  let hf := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := D)
  have e : whiskerLeft (toKaroubi C) (hf.preimageIso σ).hom = σ.hom := hf.map_preimage σ.hom
  exact ⟨hf.preimageIso σ, ⟨(isMonoidal_whiskerLeft_toKaroubi_iff _).1 (by rwa [e]), Iso.ext e⟩,
    fun τ h ↦ Iso.ext (hf.map_injective ((congrArg Iso.hom h.2).trans e.symm))⟩

end Transformations

end Idempotents

open Idempotents

variable [IsIdempotentComplete D]

/-- The extension `Karoubi C ⥤ D` of `F` restricts to `F` as a lax monoidal functor. -/
instance Functor.isMonoidal_toKaroubiCompFunctorExtensionIso_hom (F : C ⥤ D) [F.LaxMonoidal] :
    NatTrans.IsMonoidal F.toKaroubiCompFunctorExtensionIso.hom := by
  let E := toKaroubiEquivalence D
  let a : toKaroubi C ⋙ (functorExtension₂ C D).obj F ⟶ F ⋙ E.functor :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).hom.app F
  have ha : NatTrans.IsMonoidal a :=
    isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_hom_app F
  have hE : NatTrans.IsMonoidal E.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal E.unit)
  have h₁ : NatTrans.IsMonoidal (whiskerLeft F E.unitIso.inv ≫ F.rightUnitor.hom) :=
    @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance inferInstance
  have h₂ := @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstance : NatTrans.IsMonoidal (Functor.associator F E.functor E.inverse).hom) h₁
  have h₃ := @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstance : NatTrans.IsMonoidal (whiskerRight a E.inverse)) h₂
  have h₄ := @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inferInstance : NatTrans.IsMonoidal (Functor.associator (toKaroubi C)
      ((functorExtension₂ C D).obj F) E.inverse).inv) h₃
  have e : F.toKaroubiCompFunctorExtensionIso.hom =
      (Functor.associator (toKaroubi C) ((functorExtension₂ C D).obj F) E.inverse).inv ≫
        whiskerRight a E.inverse ≫ (Functor.associator F E.functor E.inverse).hom ≫
          whiskerLeft F E.unitIso.inv ≫ F.rightUnitor.hom :=
    -- The associators and the unitor have identity components.
    NatTrans.ext <| funext fun X ↦ (F.toKaroubiCompFunctorExtensionIso_hom_app X).trans
      ((Category.id_comp _).trans
        (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))).symm
  rw [e]
  exact h₄

/-- The extension of a lax monoidal functor `F` to `Karoubi C` is unique up to a unique monoidal
isomorphism: a lax monoidal functor `G` on `Karoubi C` with a monoidal isomorphism from its
restriction to `F` is isomorphic to the extension, compatibly with the restrictions. -/
theorem Idempotents.existsUnique_isMonoidal_iso_functorExtension {F : C ⥤ D} [F.LaxMonoidal]
    {G : Karoubi C ⥤ D} [G.LaxMonoidal] (σ : toKaroubi C ⋙ G ≅ F)
    [NatTrans.IsMonoidal σ.hom] :
    ∃! τ : G ≅ (functorExtension C D).obj F, NatTrans.IsMonoidal τ.hom ∧
      isoWhiskerLeft (toKaroubi C) τ ≪≫ F.toKaroubiCompFunctorExtensionIso = σ := by
  have : NatTrans.IsMonoidal (σ ≪≫ F.toKaroubiCompFunctorExtensionIso.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (σ.hom ≫ F.toKaroubiCompFunctorExtensionIso.inv))
  refine (existsUnique_congr fun τ ↦ and_congr_right fun _ ↦ ?_).1
    (existsUnique_isMonoidal_isoWhiskerLeft_toKaroubi_eq
      (σ ≪≫ F.toKaroubiCompFunctorExtensionIso.symm))
  exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [← h]⟩

end CategoryTheory

namespace TauCeti.MonoidalFunctor

open CategoryTheory Idempotents

variable (C D : Type*) [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

instance faithful_whiskeringLeft_toKaroubi :
    (whiskeringLeft (of (toKaroubi C)) D).Faithful where
  map_injective h := hom_ext <| whiskeringLeftObjToKaroubiFullyFaithful.map_injective <|
    congrArg (fun α ↦ α.hom.hom) h

instance full_whiskeringLeft_toKaroubi : (whiskeringLeft (of (toKaroubi C)) D).Full where
  map_surjective {F G} α := by
    have : NatTrans.IsMonoidal (F₁ := toKaroubi C ⋙ F.toFunctor) (F₂ := toKaroubi C ⋙ G.toFunctor)
      α.hom.hom := α.hom.isMonoidal
    obtain ⟨τ, ⟨_, h⟩, -⟩ := existsUnique_isMonoidal_whiskerLeft_toKaroubi_eq
      (F := F.toFunctor) (G := G.toFunctor) α.hom.hom
    exact ⟨homMk τ, hom_ext h⟩

/-- **Monoidal universal property of the idempotent completion.** For `D` idempotent complete,
restriction along `toKaroubi C` is an equivalence from the category of strong monoidal functors
`Karoubi C ⥤ D` to the category of strong monoidal functors `C ⥤ D`. -/
instance isEquivalence_whiskeringLeft_toKaroubi [IsIdempotentComplete D] :
    (whiskeringLeft (of (toKaroubi C)) D).IsEquivalence where
  essSurj := ⟨fun F ↦ ⟨of ((functorExtension C D).obj F.toFunctor),
    ⟨@isoMk _ _ _ _ _ _ (of (toKaroubi C ⋙ (functorExtension C D).obj F.toFunctor)) F
      F.toFunctor.toKaroubiCompFunctorExtensionIso
      F.toFunctor.isMonoidal_toKaroubiCompFunctorExtensionIso_hom⟩⟩⟩

end TauCeti.MonoidalFunctor
