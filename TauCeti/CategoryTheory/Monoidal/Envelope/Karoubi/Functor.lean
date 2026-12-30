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
The tensorator of a lax monoidal `F` is composed with the image of the idempotent, and so is the
cotensorator of an oplax monoidal `F`. When `D` is idempotent complete, the extension
`(functorExtension C D).obj F : Karoubi C ⥤ D`, which sends `(X, p)` to the image of `F p`, is again
of the same kind. If `F` is lax monoidal, the extension restricts to `F` as a lax monoidal functor.

A monoidal natural transformation between the restrictions to `C` of two lax monoidal functors on
`Karoubi C` lifts to a unique natural transformation, and the lift is monoidal. Therefore the
extension of a lax monoidal functor is unique up to a unique monoidal isomorphism that is compatible
with the given isomorphisms of the restrictions with `F`. If `D` is idempotent complete, restriction
to `C` is an equivalence from the strong monoidal functors `Karoubi C ⥤ D` to the strong monoidal
functors `C ⥤ D`. No additivity is needed. This is the monoidal refinement of Mathlib's universal
property `CategoryTheory.Idempotents.karoubiUniversal` of the idempotent completion.

This lets one construct monoidal functors out of an idempotent completion, such as a category of
Temperley-Lieb type, from their values on the original category.

## Main declarations

* `CategoryTheory.Idempotents.functorExtension₂LaxMonoidal`, `functorExtension₂OplaxMonoidal` and
  `functorExtension₂Monoidal`: the structures on `(functorExtension₂ C D).obj F`.
* `CategoryTheory.Idempotents.Karoubi.retractTensorLeft` and
  `CategoryTheory.Idempotents.Karoubi.retractTensorRight`: for `P = (X, p)`, the functors `P ⊗ -`
  and `- ⊗ P` are retracts of the extensions of `X ⊗ -` and `- ⊗ X`.
* `CategoryTheory.Idempotents.functorExtensionLaxMonoidal`, `functorExtensionOplaxMonoidal` and
  `functorExtensionMonoidal`: the structures on `(functorExtension C D).obj F`.
* `CategoryTheory.Idempotents.isMonoidal_functorExtension₂_map` and
  `isMonoidal_functorExtension_map`: the extension of a monoidal transformation is monoidal.
* `CategoryTheory.Idempotents.isMonoidal_functorExtension₂Id_hom` and
  `isMonoidal_functorExtension₂Comp_hom`: the comparisons of the extension with identities and
  composites are monoidal.
* `CategoryTheory.Functor.isMonoidal_toKaroubiCompFunctorExtensionIso_hom`: the restriction of the
  extension is isomorphic to `F` as a lax monoidal functor.
* `CategoryTheory.Idempotents.isMonoidal_whiskerLeft_toKaroubi_iff`: a natural transformation on
  `Karoubi C` is monoidal exactly when its restriction to `C` is.
* `CategoryTheory.Idempotents.existsUnique_isMonoidal_iso_functorExtension`: the uniqueness of the
  extension.
* `TauCeti.MonoidalFunctor.isEquivalence_whiskeringLeft_toKaroubi`: for `D` idempotent complete,
  restriction to `C` is an equivalence of categories of strong monoidal functors.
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

/-- The extension of a monoidal transformation to the idempotent completions is monoidal. -/
instance isMonoidal_functorExtension₂_map {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : NatTrans.IsMonoidal ((functorExtension₂ C D).map τ) where
  unit := by ext; simp
  tensor P Q := by
    have h : μ F P.X Q.X ≫ F.map (P.p ⊗ₘ Q.p) ≫ τ.app (P.X ⊗ Q.X) =
        (F.map P.p ≫ τ.app P.X ⊗ₘ F.map Q.p ≫ τ.app Q.X) ≫ μ G P.X Q.X ≫
          G.map (P.p ⊗ₘ Q.p) := by
      rw [← tensorHom_comp_tensorHom, Category.assoc, ← NatTrans.IsMonoidal.tensor_assoc]
      simp only [← τ.naturality, μ_natural_assoc, ← F.map_comp_assoc, tensorHom_comp_tensorHom,
        Karoubi.idem]
    ext
    simpa [← Functor.map_comp] using h

/-- The comparison of the extension of the identity functor with the identity is monoidal. -/
instance isMonoidal_functorExtension₂Id_hom :
    NatTrans.IsMonoidal (functorExtension₂Id C).hom where
  unit := by ext; simp
  tensor P Q := by ext; simp

/-- The comparison of the extension of a composite with the composite of the extensions is
monoidal. -/
instance isMonoidal_functorExtension₂Comp_hom {E : Type*} [Category* E] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] :
    NatTrans.IsMonoidal (functorExtension₂Comp F G).hom where
  unit := by ext; simp
  tensor P Q := by ext; simp [← Functor.map_comp]

end Extension₂

/-! ### Tensoring with a formal direct factor -/

namespace Karoubi

/-- For an object `P = (X, p)` of `Karoubi C`, the functor `P ⊗ -` is a retract of the extension of
`X ⊗ -` to `Karoubi C`. The section and the retraction are given by `p`. -/
def retractTensorLeft (P : Karoubi C) :
    Retract (tensorLeft P) ((functorExtension₂ C C).obj (tensorLeft P.X)) where
  i :=
    { app Q := ⟨P.p ⊗ₘ Q.p, by simp [tensorHom_comp_whiskerLeft]⟩
      naturality _ _ _ := by ext; simp [tensorHom_comp_whiskerLeft] }
  r :=
    { app Q := ⟨P.p ⊗ₘ Q.p, by simp [whiskerLeft_comp_tensorHom]⟩
      naturality _ _ _ := by ext; simp [whiskerLeft_comp_tensorHom] }
  retract := by ext; simp

@[simp]
lemma retractTensorLeft_i_app_f (P Q : Karoubi C) :
    ((retractTensorLeft P).i.app Q).f = P.p ⊗ₘ Q.p :=
  (rfl)

@[simp]
lemma retractTensorLeft_r_app_f (P Q : Karoubi C) :
    ((retractTensorLeft P).r.app Q).f = P.p ⊗ₘ Q.p :=
  (rfl)

/-- For an object `P = (X, p)` of `Karoubi C`, the functor `- ⊗ P` is a retract of the extension of
`- ⊗ X` to `Karoubi C`. The section and the retraction are given by `p`. -/
def retractTensorRight (P : Karoubi C) :
    Retract (tensorRight P) ((functorExtension₂ C C).obj (tensorRight P.X)) where
  i :=
    { app Q := ⟨Q.p ⊗ₘ P.p, by simp [tensorHom_comp_whiskerRight]⟩
      naturality _ _ _ := by ext; simp [tensorHom_comp_whiskerRight] }
  r :=
    { app Q := ⟨Q.p ⊗ₘ P.p, by simp [whiskerRight_comp_tensorHom]⟩
      naturality _ _ _ := by ext; simp [whiskerRight_comp_tensorHom] }
  retract := by ext; simp

@[simp]
lemma retractTensorRight_i_app_f (P Q : Karoubi C) :
    ((retractTensorRight P).i.app Q).f = Q.p ⊗ₘ P.p :=
  (rfl)

@[simp]
lemma retractTensorRight_r_app_f (P Q : Karoubi C) :
    ((retractTensorRight P).r.app Q).f = Q.p ⊗ₘ P.p :=
  (rfl)

/-- Whiskering with a morphism `f` of `Karoubi C` in the first variable is induced by whiskering
with the underlying morphism of `f`. -/
lemma retractTensorLeft_r_comp_map_comp_i {P Q : Karoubi C} (f : P ⟶ Q) :
    (retractTensorLeft P).r ≫ (curriedTensor (Karoubi C)).map f ≫ (retractTensorLeft Q).i =
      (functorExtension₂ C C).map ((curriedTensor C).map f.f) := by
  ext
  simp [← tensorHom_def]

/-- Whiskering with a morphism `f` of `Karoubi C` in the second variable is induced by whiskering
with the underlying morphism of `f`. -/
lemma retractTensorRight_r_comp_map_comp_i {P Q : Karoubi C} (f : P ⟶ Q) :
    (retractTensorRight P).r ≫ (curriedTensor (Karoubi C)).flip.map f ≫
        (retractTensorRight Q).i =
      (functorExtension₂ C C).map ((curriedTensor C).flip.map f.f) := by
  ext
  simp [← tensorHom_def']

end Karoubi

/-! ### The extension to an idempotent complete category -/

section Extension

variable [IsIdempotentComplete D] (F : C ⥤ D)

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

@[simp]
theorem functorExtension_ε [F.LaxMonoidal] :
    ε ((functorExtension C D).obj F) = ε (toKaroubiEquivalence D).inverse ≫
      (toKaroubiEquivalence D).inverse.map (ε ((functorExtension₂ C D).obj F)) :=
  (rfl)

@[simp]
theorem functorExtension_μ [F.LaxMonoidal] (P Q : Karoubi C) :
    μ ((functorExtension C D).obj F) P Q = μ (toKaroubiEquivalence D).inverse _ _ ≫
      (toKaroubiEquivalence D).inverse.map (μ ((functorExtension₂ C D).obj F) P Q) :=
  (rfl)

@[simp]
theorem functorExtension_η [F.OplaxMonoidal] :
    η ((functorExtension C D).obj F) =
      (toKaroubiEquivalence D).inverse.map (η ((functorExtension₂ C D).obj F)) ≫
        η (toKaroubiEquivalence D).inverse :=
  (rfl)

@[simp]
theorem functorExtension_δ [F.OplaxMonoidal] (P Q : Karoubi C) :
    δ ((functorExtension C D).obj F) P Q =
      (toKaroubiEquivalence D).inverse.map (δ ((functorExtension₂ C D).obj F) P Q) ≫
        δ (toKaroubiEquivalence D).inverse _ _ :=
  (rfl)

/-- The extension of a monoidal transformation to functors `Karoubi C ⥤ D` is monoidal. -/
instance isMonoidal_functorExtension_map {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : NatTrans.IsMonoidal ((functorExtension C D).map τ) :=
  inferInstanceAs (NatTrans.IsMonoidal
    (whiskerRight ((functorExtension₂ C D).map τ) (toKaroubiEquivalence D).inverse))

end Extension

/-! ### Monoidal transformations on `Karoubi C` -/

section Transformations

variable {F G : Karoubi C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]

/-- A natural transformation between lax monoidal functors on `Karoubi C` is monoidal exactly when
its restriction to `C` is monoidal. -/
@[simp]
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
    rw [← cancel_epi (F.map P.decompId_p ⊗ₘ F.map Q.decompId_p)]
    calc
      _ = (μ F (P.X : Karoubi C) (Q.X : Karoubi C) ≫ τ.app _) ≫
          G.map (P.decompId_p ⊗ₘ Q.decompId_p) := by
        simp only [μ_natural_assoc, τ.naturality, Category.assoc]
      _ = ((τ.app (P.X : Karoubi C) ⊗ₘ τ.app (Q.X : Karoubi C)) ≫ μ G _ _) ≫
          G.map (P.decompId_p ⊗ₘ Q.decompId_p) := by rw [h]
      _ = _ := by
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, τ.naturality]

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
  let i : toKaroubi C ⋙ (functorExtension₂ C D).obj F ≅ F ⋙ (toKaroubiEquivalence D).functor :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F
  have : NatTrans.IsMonoidal i.hom :=
    isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_hom_app F
  rw [toKaroubiCompFunctorExtensionIso_eq]
  exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator (toKaroubi C)
    ((functorExtension₂ C D).obj F) (toKaroubiEquivalence D).inverse).inv ≫
      (Iso.compInverseIso i).hom))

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
