/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Extending a functor to the additive and idempotent completion

Let `C` be a preadditive category and let `D` be an idempotent complete preadditive category with
finite biproducts. An additive functor `F : C ⥤ D` extends to `Karoubi (Mat_ C)`, the completion of
`C` under finite direct sums and images of idempotents, first along `Mat_.embedding C`
(`CategoryTheory.Functor.liftToBiproducts`) and then along `toKaroubi (Mat_ C)`
(`CategoryTheory.Idempotents.functorExtension`). This file defines the composite extension
`CategoryTheory.Functor.envelopeExtension` and proves that, for `F` fully faithful, it is an
equivalence if and only if every object of `D` is a direct summand of a finite direct sum of objects
`F.obj X`.

The extension is an abbreviation, so the instances for the two steps apply to it. In particular it
is additive.

Full faithfulness of `F` is needed. The functor from the category with one object and endomorphism
ring `K[ε]/(ε²)` to the finite-dimensional `K`-vector spaces which sends the object to `K` and `ε`
to `0` is full, and every vector space is a direct sum of copies of `K`, but its extension is not
faithful. For the essential image, the functor from the category with one object and endomorphism
ring `ℤ` to the finitely generated projective `ℤ/6`-modules which sends the object to `ℤ/6` is full,
but its extension only reaches the free modules, and not the direct summand `ℤ/2` of `ℤ/6`.

## Main definitions

* `CategoryTheory.Functor.envelopeExtension`: the extension.
* `CategoryTheory.Functor.embeddingEnvelopeExtensionIso`: its restriction to `C` is `F`.
* `CategoryTheory.Functor.FullyFaithful.envelopeExtension`: the extension of a fully faithful
  functor is fully faithful.

## Main results

* `CategoryTheory.Functor.FullyFaithful.essImage_envelopeExtension_iff`: the essential image of the
  extension.
* `CategoryTheory.Functor.FullyFaithful.isEquivalence_envelopeExtension_iff`: the recognition
  criterion.
-/

public section

open CategoryTheory Limits Idempotents

noncomputable section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  [HasFiniteBiproducts D] [IsIdempotentComplete D] (F : C ⥤ D) [F.Additive]

/-- The extension of an additive functor to the completion of its source under finite direct sums
and images of idempotents. -/
abbrev envelopeExtension : Karoubi (Mat_ C) ⥤ D :=
  (functorExtension (Mat_ C) D).obj F.liftToBiproducts

/-- The restriction of the extension to the original category is the original functor. -/
def embeddingEnvelopeExtensionIso :
    (Mat_.embedding C ⋙ toKaroubi (Mat_ C)) ⋙ F.envelopeExtension ≅ F :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (Mat_.embedding C) F.liftToBiproducts.toKaroubiCompFunctorExtensionIso ≪≫
      F.embeddingLiftToBiproductsIso

/-- The defining equation: the restriction isomorphism is the associator, followed by the
restriction isomorphisms of the two steps. -/
theorem embeddingEnvelopeExtensionIso_eq :
    F.embeddingEnvelopeExtensionIso =
      Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (Mat_.embedding C) F.liftToBiproducts.toKaroubiCompFunctorExtensionIso ≪≫
          F.embeddingLiftToBiproductsIso :=
  (rfl)

/-- The components of the restriction isomorphism are the composites of those of the restriction
isomorphisms of the two steps. -/
@[simp]
theorem embeddingEnvelopeExtensionIso_hom_app (X : C) :
    F.embeddingEnvelopeExtensionIso.hom.app X =
      F.liftToBiproducts.toKaroubiCompFunctorExtensionIso.hom.app ((Mat_.embedding C).obj X) ≫
        F.embeddingLiftToBiproductsIso.hom.app X := by
  rw [embeddingEnvelopeExtensionIso_eq, Iso.trans_hom, NatTrans.comp_app, associator_hom_app,
    Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app]
  -- The components of the associator are identities.
  exact Category.id_comp _

/-- The components of the inverse of the restriction isomorphism are the composites of those of the
inverses of the restriction isomorphisms of the two steps. -/
@[simp]
theorem embeddingEnvelopeExtensionIso_inv_app (X : C) :
    F.embeddingEnvelopeExtensionIso.inv.app X =
      F.embeddingLiftToBiproductsIso.inv.app X ≫
        F.liftToBiproducts.toKaroubiCompFunctorExtensionIso.inv.app ((Mat_.embedding C).obj X) := by
  rw [embeddingEnvelopeExtensionIso_eq, Iso.trans_inv, NatTrans.comp_app, associator_inv_app,
    Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv, whiskerLeft_app]
  -- The components of the associator are identities.
  exact Category.comp_id _

namespace FullyFaithful

variable {F} (hF : F.FullyFaithful)

/-- The extension of a fully faithful functor is fully faithful. -/
def envelopeExtension : F.envelopeExtension.FullyFaithful :=
  hF.liftToBiproducts.functorExtension

include hF

/-- The essential image of the extension of a fully faithful functor consists of the direct
summands of the finite direct sums of its values. -/
theorem essImage_envelopeExtension_iff (X : D) :
    F.envelopeExtension.essImage X ↔
      ∃ (κ : Type) (_ : Fintype κ) (Y : κ → C), Nonempty (Retract X (⨁ fun i ↦ F.obj (Y i))) := by
  rw [hF.liftToBiproducts.essImage_functorExtension, ObjectProperty.prop_retractClosure_iff]
  constructor
  · rintro ⟨_, ⟨Y, ⟨e⟩⟩, ⟨r⟩⟩
    exact ⟨Y.ι, inferInstance, Y.X,
      ⟨r.trans (Retract.ofIso (e.symm ≪≫ F.liftToBiproductsObjIso Y))⟩⟩
  · rintro ⟨κ, _, Y, ⟨r⟩⟩
    exact ⟨_, ⟨⟨κ, Y⟩, ⟨F.liftToBiproductsObjIso ⟨κ, Y⟩⟩⟩, ⟨r⟩⟩

/-- **The recognition criterion for the additive and idempotent completion.** The extension of a
fully faithful functor `F` to `Karoubi (Mat_ C)` is an equivalence if and only if every object of
`D` is a direct summand of a finite direct sum of values of `F`. -/
theorem isEquivalence_envelopeExtension_iff :
    F.envelopeExtension.IsEquivalence ↔
      ∀ X : D, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → C),
        Nonempty (Retract X (⨁ fun i ↦ F.obj (Y i))) :=
  ⟨fun h X ↦ (hF.essImage_envelopeExtension_iff X).mp (h.essSurj.mem_essImage X), fun h ↦
    { faithful := hF.envelopeExtension.faithful
      full := hF.envelopeExtension.full
      essSurj := ⟨fun X ↦ (hF.essImage_envelopeExtension_iff X).mpr (h X)⟩ }⟩

end FullyFaithful

end CategoryTheory.Functor
