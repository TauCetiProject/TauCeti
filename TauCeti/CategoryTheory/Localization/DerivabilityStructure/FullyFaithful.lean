/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic
import TauCeti.CategoryTheory.GuitartExact.FullyFaithful
import TauCeti.CategoryTheory.Localization.LocalizerMorphism

/-!
# Fully faithful derivability structures are localized equivalences

Let `Φ` be a left derivability structure whose underlying functor `C₁ ⥤ C₂` is fully faithful, such
as the inclusion of a class of adapted objects: K-flat complexes in all complexes, for example. Then
`Φ` induces an equivalence of the localized categories, so the localization of `C₂` is a
localization of `C₁`. The same holds for right derivability structures.

Essential surjectivity is the existence of resolutions. Full faithfulness is a general property of
Guitart exact squares (`CategoryTheory.TwoSquare.GuitartExact.full_right`,
`CategoryTheory.TwoSquare.GuitartExact.faithful_right`).

## Main results

* `LocalizerMorphism.isLocalizedEquivalence_of_isLeftDerivabilityStructure_of_fullyFaithful` and
  `LocalizerMorphism.isLocalizedEquivalence_of_isRightDerivabilityStructure_of_fullyFaithful`:
  the two equivalences of localized categories.

## References

* Bruno Kahn and Georges Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008),
  1286–1318.
-/

public section

namespace CategoryTheory

namespace LocalizerMorphism

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] {W₁ : MorphismProperty C₁}
  {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)

/-- A left derivability structure with fully faithful underlying functor induces an equivalence of
localized categories. -/
theorem isLocalizedEquivalence_of_isLeftDerivabilityStructure_of_fullyFaithful
    [Φ.IsLeftDerivabilityStructure] [Φ.functor.Full] [Φ.functor.Faithful] :
    Φ.IsLocalizedEquivalence where
  isEquivalence := by
    let F := Φ.localizedFunctor W₁.Q W₂.Q
    let e : Φ.functor ⋙ W₂.Q ≅ W₁.Q ⋙ F := CatCommSq.iso ..
    have := Localization.essSurj W₁.Q W₁
    have := Φ.essSurj_of_hasLeftResolutions W₂.Q
    have hw : TwoSquare.GuitartExact e.inv := inferInstance
    have (X : C₁) : Mono (NatTrans.app e.inv X) := inferInstance
    have : F.Full := TwoSquare.GuitartExact.full_right e.inv
    have : F.Faithful := TwoSquare.GuitartExact.faithful_right e.inv
    have : (W₁.Q ⋙ F).EssSurj := Functor.essSurj_of_iso e
    have : F.EssSurj := ⟨fun Y ↦ ⟨_, ⟨(W₁.Q ⋙ F).objObjPreimageIso Y⟩⟩⟩
    exact { }

/-- A right derivability structure with fully faithful underlying functor induces an equivalence of
localized categories. -/
theorem isLocalizedEquivalence_of_isRightDerivabilityStructure_of_fullyFaithful
    [Φ.IsRightDerivabilityStructure] [Φ.functor.Full] [Φ.functor.Faithful] :
    Φ.IsLocalizedEquivalence :=
  have : Φ.op.IsLeftDerivabilityStructure := Φ.isRightDerivabilityStructure_iff_op.1 inferInstance
  have : Φ.op.functor.Full := inferInstanceAs Φ.functor.op.Full
  have : Φ.op.functor.Faithful := inferInstanceAs Φ.functor.op.Faithful
  Φ.isLocalizedEquivalence_iff_op.2
    Φ.op.isLocalizedEquivalence_of_isLeftDerivabilityStructure_of_fullyFaithful

end LocalizerMorphism

end CategoryTheory
