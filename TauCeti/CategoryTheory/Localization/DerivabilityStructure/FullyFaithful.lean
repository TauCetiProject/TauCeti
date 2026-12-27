/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic

/-!
# Fully faithful derivability structures are localized equivalences

Let `Φ` be a left derivability structure whose underlying functor `C₁ ⥤ C₂` is fully faithful, such
as the inclusion of a class of adapted objects: K-flat complexes in all complexes, for example. Then
`Φ` induces an equivalence of the localized categories
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_isLeftDerivabilityStructure`), so the
localization of `C₂` is a localization of `C₁`. The same holds for right derivability structures
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_isRightDerivabilityStructure`).

Essential surjectivity is the existence of resolutions. Full faithfulness holds for every
Guitart exact square with invertible 2-cell in which the left functor is fully faithful and the top
functor is essentially surjective: the right functor is then fully faithful
(`CategoryTheory.TwoSquare.GuitartExact.full_right`,
`CategoryTheory.TwoSquare.GuitartExact.faithful_right`).

## References

* Bruno Kahn and Georges Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008),
  1286–1318.
-/

public section

namespace CategoryTheory

open Category

namespace TwoSquare.GuitartExact

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} (w : TwoSquare T L R B)
  [w.GuitartExact] [T.EssSurj] [L.Full]

include w

/-- In a Guitart exact square whose 2-cell is a monomorphism, the right functor is full if the left
functor is full and the top functor is essentially surjective. -/
theorem full_right [∀ X, Mono (w.app X)] : R.Full where
  map_surjective {X Y} g := by
    let e := T.objObjPreimageIso Y
    obtain ⟨A⟩ : Nonempty (w.StructuredArrowRightwards
      (g ≫ R.map e.inv ≫ w.app (T.objPreimage Y))) := inferInstance
    obtain ⟨Z, a, b, comm, -⟩ := StructuredArrowRightwards.mk_surjective A
    obtain ⟨b, rfl⟩ := L.map_surjective b
    refine ⟨a ≫ T.map b ≫ e.hom, ?_⟩
    have h : R.map (a ≫ T.map b) = g ≫ R.map e.inv := by
      rw [← cancel_mono (w.app _), Category.assoc, ← comm, R.map_comp, Category.assoc]
      exact congr(_ ≫ $(w.naturality b))
    rw [← Category.assoc, R.map_comp, h, Category.assoc, ← R.map_comp, e.inv_hom_id, R.map_id,
      comp_id]

/-- In a Guitart exact square, the right functor is faithful if the left functor is fully faithful
and the top functor is essentially surjective. -/
theorem faithful_right [L.Faithful] : R.Faithful where
  map_injective {X Y} f f' hf := by
    let e := T.objObjPreimageIso Y
    let Y₁ := T.objPreimage Y
    rw [← cancel_mono e.inv]
    let g : R.obj X ⟶ B.obj (L.obj Y₁) := R.map (f ≫ e.inv) ≫ w.app Y₁
    -- A factorization `(Z, a, b)` of `g` determines the morphism `a ≫ T b` from `X` to `T Y₁`,
    -- which is invariant under morphisms of factorizations.
    let F (A : w.StructuredArrowRightwards g) : X ⟶ T.obj Y₁ :=
      A.hom.left ≫ T.map (L.preimage A.right.hom)
    let A := StructuredArrowRightwards.mk w g Y₁ (f ≫ e.inv) (𝟙 _) (by simp [g])
    let A' := StructuredArrowRightwards.mk w g Y₁ (f' ≫ e.inv) (𝟙 _) (by simp [g, hf])
    have h : F A = F A' := constant_of_preserves_morphisms F (fun A₁ A₂ φ ↦ by
      have h₁ : A₁.hom.left ≫ T.map φ.right.left = A₂.hom.left :=
        congr(CommaMorphism.left $(StructuredArrow.w φ))
      have h₂ : φ.right.left ≫ L.preimage A₂.right.hom = L.preimage A₁.right.hom :=
        L.map_injective (by simp)
      simp only [F, ← h₁, ← h₂, Category.assoc, T.map_comp]) A A'
    simpa [F, A, A'] using h

end TwoSquare.GuitartExact

namespace LocalizerMorphism

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] {W₁ : MorphismProperty C₁}
  {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)

/-- A left derivability structure with fully faithful underlying functor induces an equivalence of
localized categories. -/
theorem isLocalizedEquivalence_of_isLeftDerivabilityStructure [Φ.IsLeftDerivabilityStructure]
    [Φ.functor.Full] [Φ.functor.Faithful] : Φ.IsLocalizedEquivalence where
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
theorem isLocalizedEquivalence_of_isRightDerivabilityStructure [Φ.IsRightDerivabilityStructure]
    [Φ.functor.Full] [Φ.functor.Faithful] : Φ.IsLocalizedEquivalence where
  isEquivalence := by
    let F := Φ.localizedFunctor W₁.Q W₂.Q
    have : Φ.op.IsLeftDerivabilityStructure := Φ.isRightDerivabilityStructure_iff_op.1 inferInstance
    have : Φ.op.functor.Full := inferInstanceAs Φ.functor.op.Full
    have : Φ.op.functor.Faithful := inferInstanceAs Φ.functor.op.Faithful
    have := Φ.op.isLocalizedEquivalence_of_isLeftDerivabilityStructure
    let : CatCommSq Φ.op.functor W₁.Q.op W₂.Q.op F.op :=
      ⟨NatIso.op (CatCommSq.iso Φ.functor W₁.Q W₂.Q F).symm⟩
    have : F.op.IsEquivalence := Φ.op.isEquivalence W₁.Q.op W₂.Q.op F.op
    exact inferInstanceAs F.op.asEquivalence.unop.functor.IsEquivalence

end LocalizerMorphism

end CategoryTheory
