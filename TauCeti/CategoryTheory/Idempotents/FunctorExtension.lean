/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Retract.Basic

/-!
# Extending fully faithful functors across the Karoubi envelope

A fully faithful functor to an idempotent-complete category extends to a fully faithful functor
on the Karoubi envelope. Its essential image consists of retracts of objects in the original
essential image. More generally, the essential image of any fully faithful functor out of
`Karoubi C` is the retract closure of the essential image of its restriction to `C`
(`CategoryTheory.Functor.FullyFaithful.essImage_eq_retractClosure`).

The extension `Karoubi C ⥤ Karoubi D` of a fully faithful functor `F : C ⥤ D` is therefore an
equivalence exactly when every object of `D` is a retract of an object of the essential image of
`F` (`CategoryTheory.Functor.FullyFaithful.essSurj_functorExtension₂_iff`); that essential
surjectivity forces this uses that fully faithful functors reflect retracts
(`CategoryTheory.Functor.FullyFaithful.preimageRetract`). In that case
`CategoryTheory.Functor.FullyFaithful.karoubiEquivalence` is the resulting equivalence
`Karoubi C ≌ Karoubi D`. If `D` is idempotent complete, the extension `Karoubi C ⥤ D` is an
equivalence too (`CategoryTheory.Functor.FullyFaithful.isEquivalence_functorExtension`), and
`CategoryTheory.Functor.FullyFaithful.karoubiEquivalenceOfIsIdempotentComplete` is the resulting
equivalence `Karoubi C ≌ D`, which restricts to `F`.
This is the cofinality statement for idempotent completions: for
instance, a dense triangulated subcategory has the same idempotent completion as its ambient
category.

A natural transformation between functors out of `Karoubi C` is determined by its components at
the objects of `C` (`CategoryTheory.Idempotents.natTrans_ext`). The extension `functorExtension₂`
of functors to Karoubi envelopes is compatible with identities and composites:
`CategoryTheory.Idempotents.functorExtension₂Id` identifies the extension of
`𝟭 C` with `𝟭 (Karoubi C)`, and `CategoryTheory.Idempotents.functorExtension₂Comp` identifies
the extension of `F ⋙ G` with the composite of the extensions. Both have identity components.
The extensions `(functorExtension₁ C D).obj F`, `(functorExtension₂ C D).obj F` and, for `D`
idempotent complete, `(functorExtension C D).obj F` of an additive functor `F` between preadditive
categories are additive.

The idempotent completion of an essentially small category is essentially small
(`CategoryTheory.Idempotents.essentiallySmall_karoubi`).

## References

* M. Schlichting, *Negative K-theory of derived categories*, preprint (2003), Facts 1.2.
-/

public section

namespace CategoryTheory

open Idempotents CategoryTheory.Functor

universe w

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

namespace Functor

/-- Restriction of the extension to the original category recovers the original functor. -/
noncomputable def toKaroubiCompFunctorExtensionIso [IsIdempotentComplete D] (F : C ⥤ D) :
    toKaroubi C ⋙ (functorExtension C D).obj F ≅ F :=
  (Functor.associator (toKaroubi C) ((functorExtension₂ C D).obj F)
    (toKaroubiEquivalence D).inverse).symm ≪≫
    Iso.compInverseIso (G := F) (H := toKaroubiEquivalence D)
      ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F)

/-- The defining equation: the restriction isomorphism is the associator, followed by the
isomorphism that `CategoryTheory.Iso.compInverseIso` gives for the equivalence `D ≌ Karoubi D`. -/
theorem toKaroubiCompFunctorExtensionIso_eq [IsIdempotentComplete D] (F : C ⥤ D) :
    F.toKaroubiCompFunctorExtensionIso =
      (Functor.associator (toKaroubi C) ((functorExtension₂ C D).obj F)
        (toKaroubiEquivalence D).inverse).symm ≪≫
      Iso.compInverseIso (G := F) (H := toKaroubiEquivalence D)
        ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F) :=
  (rfl)

@[simp]
theorem toKaroubiCompFunctorExtensionIso_hom_app [IsIdempotentComplete D] (F : C ⥤ D) (X : C) :
    F.toKaroubiCompFunctorExtensionIso.hom.app X =
      (toKaroubiEquivalence D).inverse.map
          (((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).hom.app F).app X) ≫
        (toKaroubiEquivalence D).unitIso.inv.app (F.obj X) := by
  rw [toKaroubiCompFunctorExtensionIso_eq]
  -- The components of the associator are identities.
  exact (Category.id_comp _).trans (Iso.compInverseIso_hom_app ..)

@[simp]
theorem toKaroubiCompFunctorExtensionIso_inv_app [IsIdempotentComplete D] (F : C ⥤ D) (X : C) :
    F.toKaroubiCompFunctorExtensionIso.inv.app X =
      (toKaroubiEquivalence D).unitIso.hom.app (F.obj X) ≫
        (toKaroubiEquivalence D).inverse.map
          (((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).inv.app F).app X) := by
  rw [toKaroubiCompFunctorExtensionIso_eq]
  -- The components of the associator are identities.
  exact (Category.comp_id _).trans (Iso.compInverseIso_inv_app ..)

end Functor

namespace Functor.FullyFaithful

/-- Extending a fully faithful functor to a functor between Karoubi envelopes preserves full
faithfulness. The preimage of a morphism between formal summands is obtained by taking the
preimage of its underlying morphism. -/
def functorExtension₂ (hF : F.FullyFaithful) :
    ((Idempotents.functorExtension₂ C D).obj F).FullyFaithful where
  preimage f := ⟨hF.preimage f.f, hF.map_injective (by simpa using f.comm)⟩
  map_preimage f := Karoubi.hom_ext _ _ (by simp)
  preimage_map f := Karoubi.hom_ext _ _ (by simp)

/-- The extension of a fully faithful functor across the Karoubi envelope is fully faithful. -/
noncomputable def functorExtension [IsIdempotentComplete D] (hF : F.FullyFaithful) :
    ((Idempotents.functorExtension C D).obj F).FullyFaithful :=
  hF.functorExtension₂.comp (ofFullyFaithful (toKaroubiEquivalence D).inverse)

/-- The essential image of a fully faithful functor out of `Karoubi C` is the retract closure of
the essential image of its restriction to `C`. -/
theorem essImage_eq_retractClosure {E : Type*} [Category* E] {G : Karoubi C ⥤ E}
    (hG : G.FullyFaithful) : G.essImage = (toKaroubi C ⋙ G).essImage.retractClosure := by
  let : G.Full := hG.full
  let : G.Faithful := hG.faithful
  refine le_antisymm (fun Y hY ↦ ?_) ?_
  · obtain ⟨P, ⟨i⟩⟩ := hY
    exact ⟨_, (toKaroubi C ⋙ G).obj_mem_essImage P.X, ⟨i.symm.retract.trans (P.retract.map G)⟩⟩
  · refine ((toKaroubi C ⋙ G).essImage.retractClosure_le_iff G.essImage).2 ?_
    rintro Y ⟨X, ⟨i⟩⟩
    exact ⟨(toKaroubi C).obj X, ⟨i⟩⟩

/-- The essential image of the extended functor is the retract closure of the original essential
image. -/
theorem essImage_functorExtension [IsIdempotentComplete D] (hF : F.FullyFaithful) :
    ((Idempotents.functorExtension C D).obj F).essImage = F.essImage.retractClosure := by
  rw [hF.functorExtension.essImage_eq_retractClosure,
    essImage_eq_of_natIso F.toKaroubiCompFunctorExtensionIso]

/-- The essential image of the extension of `F` to the Karoubi envelopes is the retract closure of
the essential image of `F ⋙ toKaroubi D`. -/
theorem essImage_functorExtension₂ (hF : F.FullyFaithful) :
    ((Idempotents.functorExtension₂ C D).obj F).essImage =
      (F ⋙ toKaroubi D).essImage.retractClosure := by
  let e : toKaroubi C ⋙ (Idempotents.functorExtension₂ C D).obj F ≅ F ⋙ toKaroubi D :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F
  rw [hF.functorExtension₂.essImage_eq_retractClosure, essImage_eq_of_natIso e]

/-- **Cofinality for idempotent completions.** The extension of a fully faithful functor
`F : C ⥤ D` to the Karoubi envelopes is essentially surjective exactly when every object of `D` is
a retract of an object of the essential image of `F`. -/
theorem essSurj_functorExtension₂_iff (hF : F.FullyFaithful) :
    ((Idempotents.functorExtension₂ C D).obj F).EssSurj ↔ F.essImage.retractClosure = ⊤ := by
  rw [essSurj_iff_essImage_eq_top, hF.essImage_functorExtension₂]
  refine ⟨fun h ↦ top_le_iff.1 fun Y _ ↦ ?_, fun h ↦ top_le_iff.1 fun P _ ↦ ?_⟩
  · -- A retract of `F.obj X` in `Karoubi D` between objects of `D` is a retract in `D`.
    obtain ⟨Z, ⟨X, ⟨i⟩⟩, ⟨r⟩⟩ := h.ge ((toKaroubi D).obj Y) trivial
    exact ⟨_, F.obj_mem_essImage X,
      ⟨(fullyFaithfulToKaroubi D).preimageRetract (r.trans i.symm.retract)⟩⟩
  · obtain ⟨Y, ⟨X, ⟨i⟩⟩, ⟨r⟩⟩ := h.ge P.X trivial
    exact ⟨_, (F ⋙ toKaroubi D).obj_mem_essImage X,
      ⟨P.retract.trans ((r.trans i.symm.retract).map (toKaroubi D))⟩⟩

/-- The extension to the Karoubi envelopes of a fully faithful functor `F : C ⥤ D` such that every
object of `D` is a retract of an object of the essential image of `F` is an equivalence. -/
theorem isEquivalence_functorExtension₂ (hF : F.FullyFaithful)
    (h : F.essImage.retractClosure = ⊤) :
    ((Idempotents.functorExtension₂ C D).obj F).IsEquivalence where
  faithful := hF.functorExtension₂.faithful
  full := hF.functorExtension₂.full
  essSurj := hF.essSurj_functorExtension₂_iff.2 h

/-- The extension to `Karoubi C` of a fully faithful functor `F : C ⥤ D` to an idempotent complete
category is an equivalence if every object of `D` is a retract of an object of the essential image
of `F`. -/
theorem isEquivalence_functorExtension [IsIdempotentComplete D] (hF : F.FullyFaithful)
    (h : F.essImage.retractClosure = ⊤) :
    ((Idempotents.functorExtension C D).obj F).IsEquivalence :=
  have := hF.isEquivalence_functorExtension₂ h
  -- By definition, `functorExtension` is `functorExtension₂` followed by the inverse of
  -- `toKaroubiEquivalence D`.
  inferInstanceAs
    ((Idempotents.functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).IsEquivalence

/-- The equivalence `Karoubi C ≌ Karoubi D` of idempotent completions induced by a fully faithful
functor `F : C ⥤ D` such that every object of `D` is a retract of an object of the essential image
of `F`. Its functor is the extension `(functorExtension₂ C D).obj F` of `F`, definitionally, so that
the shift and triangulated structures of the extension apply to it. -/
@[expose]
noncomputable def karoubiEquivalence (hF : F.FullyFaithful) (h : F.essImage.retractClosure = ⊤) :
    Karoubi C ≌ Karoubi D :=
  have := hF.isEquivalence_functorExtension₂ h
  ((Idempotents.functorExtension₂ C D).obj F).asEquivalence

@[simp]
theorem karoubiEquivalence_functor (hF : F.FullyFaithful) (h : F.essImage.retractClosure = ⊤) :
    (hF.karoubiEquivalence h).functor = (Idempotents.functorExtension₂ C D).obj F :=
  (rfl)

section IsIdempotentComplete

variable [IsIdempotentComplete D] (hF : F.FullyFaithful) (h : F.essImage.retractClosure = ⊤)

/-- The equivalence `Karoubi C ≌ D` induced by a fully faithful functor `F : C ⥤ D` to an idempotent
complete category such that every object of `D` is a retract of an object of the essential image of
`F`. This is an abbreviation for a composite of two equivalences, so that it inherits their
compatibility with shifts and triangulations. -/
noncomputable abbrev karoubiEquivalenceOfIsIdempotentComplete : Karoubi C ≌ D :=
  (hF.karoubiEquivalence h).trans (toKaroubiEquivalence D).symm

/-- The equivalence `CategoryTheory.Functor.FullyFaithful.karoubiEquivalenceOfIsIdempotentComplete`
restricts to the original functor. -/
noncomputable def toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso :
    toKaroubi C ⋙ (hF.karoubiEquivalenceOfIsIdempotentComplete h).functor ≅ F :=
  -- By definition, `functorExtension` is `functorExtension₂` followed by the inverse of
  -- `toKaroubiEquivalence D`, which is the functor of the equivalence.
  F.toKaroubiCompFunctorExtensionIso

/-- The defining equation: the restriction isomorphism is that of the extension
`(functorExtension C D).obj F`, which is the functor of the equivalence by definition. -/
theorem toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso_eq :
    hF.toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso h =
      F.toKaroubiCompFunctorExtensionIso :=
  (rfl)

@[simp]
theorem toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso_hom_app (X : C) :
    (hF.toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso h).hom.app X =
      (toKaroubiEquivalence D).inverse.map
          (((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).hom.app F).app X) ≫
        (toKaroubiEquivalence D).unitIso.inv.app (F.obj X) := by
  rw [toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso_eq]
  exact F.toKaroubiCompFunctorExtensionIso_hom_app X

@[simp]
theorem toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso_inv_app (X : C) :
    (hF.toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso h).inv.app X =
      (toKaroubiEquivalence D).unitIso.hom.app (F.obj X) ≫
        (toKaroubiEquivalence D).inverse.map
          (((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).inv.app F).app X) := by
  rw [toKaroubiCompKaroubiEquivalenceOfIsIdempotentCompleteIso_eq]
  exact F.toKaroubiCompFunctorExtensionIso_inv_app X

end IsIdempotentComplete

end Functor.FullyFaithful

namespace Idempotents

/-- The idempotent completion of an essentially small category is essentially small: it embeds in
the idempotent completion of a small model. -/
instance essentiallySmall_karoubi [EssentiallySmall.{w} C] : EssentiallySmall.{w} (Karoubi C) :=
  have : EssentiallySmall.{w} (Karoubi (SmallModel.{w} C)) := essentiallySmallSelf _
  have hF := (Functor.FullyFaithful.ofFullyFaithful
    (equivSmallModel.{w} C).functor).functorExtension₂
  have := hF.full
  have := hF.faithful
  essentiallySmall_of_fully_faithful
    ((functorExtension₂ C (SmallModel.{w} C)).obj (equivSmallModel.{w} C).functor)

variable {E : Type*} [Category* E]

/-- A natural transformation between functors out of `Karoubi C` is determined by its components
at the objects `(X : Karoubi C)` of `C`. -/
theorem natTrans_ext {G₁ G₂ : Karoubi C ⥤ E} {φ ψ : G₁ ⟶ G₂}
    (h : ∀ X : C, φ.app X = ψ.app X) : φ = ψ := by
  ext P : 2
  rw [natTrans_eq φ, natTrans_eq ψ, h]

variable (C) in
/-- The extension of the identity functor of `C` to the idempotent completion is the identity
functor. -/
def functorExtension₂Id : (functorExtension₂ C C).obj (𝟭 C) ≅ 𝟭 (Karoubi C) :=
  NatIso.ofComponents (fun P ↦ Iso.refl P)

@[simp]
theorem functorExtension₂Id_hom_app (P : Karoubi C) :
    (functorExtension₂Id C).hom.app P = 𝟙 P :=
  (rfl)

@[simp]
theorem functorExtension₂Id_inv_app (P : Karoubi C) :
    (functorExtension₂Id C).inv.app P = 𝟙 P :=
  (rfl)

/-- The extension to the idempotent completions of a composite of functors is the composite of
their extensions. -/
def functorExtension₂Comp (F : C ⥤ D) (G : D ⥤ E) :
    (functorExtension₂ C E).obj (F ⋙ G) ≅
      (functorExtension₂ C D).obj F ⋙ (functorExtension₂ D E).obj G :=
  NatIso.ofComponents (fun P ↦ Iso.refl _)

@[simp]
theorem functorExtension₂Comp_hom_app (F : C ⥤ D) (G : D ⥤ E) (P : Karoubi C) :
    (functorExtension₂Comp F G).hom.app P = 𝟙 _ :=
  (rfl)

@[simp]
theorem functorExtension₂Comp_inv_app (F : C ⥤ D) (G : D ⥤ E) (P : Karoubi C) :
    (functorExtension₂Comp F G).inv.app P = 𝟙 _ :=
  (rfl)

section Additive

variable [Preadditive C] [Preadditive D]

/-- The extension to `Karoubi C` of an additive functor `C ⥤ Karoubi D` is additive. -/
instance (F : C ⥤ Karoubi D) [F.Additive] : ((functorExtension₁ C D).obj F).Additive where
  map_add {_ _ f g} := by
    ext
    -- The extension applies `F.map` to underlying morphisms, and sums of morphisms of
    -- `Karoubi C` are sums of underlying morphisms, both definitionally.
    exact (congr_arg Karoubi.Hom.f (F.map_add (f := f.f) (g := g.f)) :)

/-- The extension to the idempotent completions of an additive functor `C ⥤ D` is additive. -/
instance (F : C ⥤ D) [F.Additive] : ((functorExtension₂ C D).obj F).Additive :=
  inferInstanceAs (((functorExtension₁ C D).obj (F ⋙ toKaroubi D)).Additive)

/-- The extension to `Karoubi C` of an additive functor to an idempotent complete category is
additive. -/
instance [IsIdempotentComplete D] (F : C ⥤ D) [F.Additive] :
    ((functorExtension C D).obj F).Additive :=
  -- By definition, `functorExtension` is `functorExtension₂` followed by the inverse of
  -- `toKaroubiEquivalence D`.
  inferInstanceAs (((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Additive)

end Additive

end Idempotents

end CategoryTheory
