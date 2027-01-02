/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import TauCeti.CategoryTheory.Localization.Homotopy.Colimits
import TauCeti.CategoryTheory.Localization.Homotopy.Reindex

/-!
# Homotopy cocartesian and homotopy cartesian squares

Let `W` be a class of morphisms of a category `C`. A commutative square in `C` is homotopy
cocartesian if it exhibits its terminal corner as a homotopy colimit of the span formed by the other
three corners, and homotopy cartesian if it exhibits its initial corner as a homotopy limit of the
cospan formed by the other three. The square is not assumed to be a pushout or a pullback.

Both properties are independent of the localizations of `C` and of the categories of spans and
cospans by which they are defined. They are invariant under isomorphisms and levelwise weak
equivalences of squares, and under exchanging the two intermediate corners.

## Main definitions

* `CategoryTheory.Square.IsHomotopyCocartesian`, `CategoryTheory.Square.IsHomotopyCartesian`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, Definition 2.3.22.
-/

public section

namespace CategoryTheory.Square

open Limits Localization

universe v u vD uD vDJ uDJ vD₁ uD₁ vD₂ uD₂ vDJ₁ uDJ₁ vDJ₂ uDJ₂

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)
  {D : Type uD} [Category.{vD} D] (L : C ⥤ D) [L.IsLocalization W]
  {DJ : Type uDJ} [Category.{vDJ} DJ]

section Cocartesian

variable (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]

/-- A commutative square is homotopy cocartesian if it exhibits its terminal corner as a homotopy
colimit of the span formed by the other three corners. -/
def IsHomotopyCocartesian (sq : Square C) : Prop :=
  IsHomotopyColimitCocone W L LJ sq.pushoutCocone

/-- A square is homotopy cocartesian if and only if its pushout cocone is a homotopy colimit
cocone. -/
lemma isHomotopyCocartesian_iff_isHomotopyColimitCocone (sq : Square C) :
    sq.IsHomotopyCocartesian W L LJ ↔ IsHomotopyColimitCocone W L LJ sq.pushoutCocone := Iff.rfl

/-- Whether a square is homotopy cocartesian does not depend on the choice of localizations. -/
theorem isHomotopyCocartesian_iff_of_isLocalization
    {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
    {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁] {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
    (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
    (LJ₁ : (WalkingSpan ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory WalkingSpan)]
    (LJ₂ : (WalkingSpan ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory WalkingSpan)]
    (sq : Square C) : sq.IsHomotopyCocartesian W L₁ LJ₁ ↔ sq.IsHomotopyCocartesian W L₂ LJ₂ :=
  isHomotopyColimitCocone_iff W L₁ L₂ LJ₁ LJ₂ sq.pushoutCocone

variable {S T : Square C}

/-- The map of spans induced by a map of squares. -/
private abbrev spanMap (φ : S ⟶ T) : span S.f₁₂ S.f₁₃ ⟶ span T.f₁₂ T.f₁₃ :=
  spanHomMk φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂ φ.comm₁₃

private lemma precompose_spanMap (φ : S ⟶ T) :
    (Cocone.precompose (spanMap φ)).obj T.pushoutCocone = S.pushoutCocone.extend φ.τ₄ := by
  refine congrArg (Cocone.mk T.X₄) (NatTrans.ext (funext ?_))
  rintro (_ | _ | _) <;> simp

private lemma isHomotopyCocartesian_iff_of_isIso (φ : S ⟶ T) [IsIso (LJ.map (spanMap φ))]
    [IsIso (L.map φ.τ₄)] : S.IsHomotopyCocartesian W L LJ ↔ T.IsHomotopyCocartesian W L LJ := by
  have h := isHomotopyColimitCocone_precompose_iff_of_isIso W L LJ (spanMap φ) T.pushoutCocone
  rw [precompose_spanMap] at h
  exact (isHomotopyColimitCocone_extend_iff_of_isIso W L LJ S.pushoutCocone φ.τ₄).symm.trans h

/-- The homotopy cocartesian squares are invariant under levelwise weak equivalences of squares. -/
theorem isHomotopyCocartesian_iff_of_weakEquivalence (φ : S ⟶ T) (h₁ : W φ.τ₁) (h₂ : W φ.τ₂)
    (h₃ : W φ.τ₃) (h₄ : W φ.τ₄) :
    S.IsHomotopyCocartesian W L LJ ↔ T.IsHomotopyCocartesian W L LJ := by
  have := Localization.inverts LJ (W.functorCategory WalkingSpan) (spanMap φ)
    (by rintro (_ | _ | _) <;> assumption)
  have := Localization.inverts L W _ h₄
  exact isHomotopyCocartesian_iff_of_isIso W L LJ φ

/-- The homotopy cocartesian squares are invariant under isomorphisms of squares. -/
theorem isHomotopyCocartesian_iff_of_iso (e : S ≅ T) :
    S.IsHomotopyCocartesian W L LJ ↔ T.IsHomotopyCocartesian W L LJ := by
  have : IsIso (spanMap e.hom) := by
    have (j : WalkingSpan) : IsIso ((spanMap e.hom).app j) := by
      rcases j with (_ | _ | _)
      exacts [inferInstanceAs (IsIso (evaluation₁.map e.hom)),
        inferInstanceAs (IsIso (evaluation₂.map e.hom)),
        inferInstanceAs (IsIso (evaluation₃.map e.hom))]
    exact NatIso.isIso_of_isIso_app _
  have : IsIso e.hom.τ₄ := inferInstanceAs (IsIso (evaluation₄.map e.hom))
  exact isHomotopyCocartesian_iff_of_isIso W L LJ e.hom

/-- The equivalence of the walking span which exchanges its two targets. -/
private def walkingSpanSwap : WalkingSpan ≌ WalkingSpan :=
  WidePushoutShape.equivalenceOfEquiv _ WalkingPair.swap

private lemma precompose_whisker_walkingSpanSwap (sq : Square C) :
    (Cocone.precompose (diagramIsoSpan _).inv).obj
      (sq.pushoutCocone.whisker walkingSpanSwap.functor) = sq.flip.pushoutCocone := by
  refine congrArg (Cocone.mk sq.X₄) (NatTrans.ext (funext ?_))
  -- The components of `diagramIsoSpan` are identities by definition.
  rintro (_ | _ | _)
  exacts [(Category.id_comp _).trans sq.fac, Category.id_comp _, Category.id_comp _]

/-- A square is homotopy cocartesian if and only if its transpose is. -/
@[simp]
theorem isHomotopyCocartesian_flip_iff (sq : Square C) :
    sq.flip.IsHomotopyCocartesian W L LJ ↔ sq.IsHomotopyCocartesian W L LJ := by
  have h := isHomotopyColimitCocone_precompose_iff_of_isIso W L LJ
    (diagramIsoSpan (walkingSpanSwap.functor ⋙ span sq.f₁₂ sq.f₁₃)).inv
    (sq.pushoutCocone.whisker walkingSpanSwap.functor)
  rw [precompose_whisker_walkingSpanSwap] at h
  exact h.trans (isHomotopyColimitCocone_whisker_iff W L LJ LJ walkingSpanSwap sq.pushoutCocone)

end Cocartesian

section Cartesian

variable (LJ : (WalkingCospan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingCospan)]

/-- A commutative square is homotopy cartesian if it exhibits its initial corner as a homotopy limit
of the cospan formed by the other three corners. -/
def IsHomotopyCartesian (sq : Square C) : Prop :=
  IsHomotopyLimitCone W L LJ sq.pullbackCone

/-- A square is homotopy cartesian if and only if its pullback cone is a homotopy limit cone. -/
lemma isHomotopyCartesian_iff_isHomotopyLimitCone (sq : Square C) :
    sq.IsHomotopyCartesian W L LJ ↔ IsHomotopyLimitCone W L LJ sq.pullbackCone := Iff.rfl

/-- Whether a square is homotopy cartesian does not depend on the choice of localizations. -/
theorem isHomotopyCartesian_iff_of_isLocalization
    {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
    {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁] {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
    (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
    (LJ₁ : (WalkingCospan ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory WalkingCospan)]
    (LJ₂ : (WalkingCospan ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory WalkingCospan)]
    (sq : Square C) : sq.IsHomotopyCartesian W L₁ LJ₁ ↔ sq.IsHomotopyCartesian W L₂ LJ₂ :=
  isHomotopyLimitCone_iff W L₁ L₂ LJ₁ LJ₂ sq.pullbackCone

variable {S T : Square C}

/-- The map of cospans induced by a map of squares. -/
private abbrev cospanMap (φ : S ⟶ T) : cospan S.f₂₄ S.f₃₄ ⟶ cospan T.f₂₄ T.f₃₄ :=
  cospanHomMk φ.τ₄ φ.τ₂ φ.τ₃ φ.comm₂₄ φ.comm₃₄

private lemma postcompose_cospanMap (φ : S ⟶ T) :
    (Cone.postcompose (cospanMap φ)).obj S.pullbackCone = T.pullbackCone.extend φ.τ₁ := by
  refine congrArg (Cone.mk S.X₁) (NatTrans.ext (funext ?_))
  rintro (_ | _ | _) <;> simp

private lemma isHomotopyCartesian_iff_of_isIso (φ : S ⟶ T) [IsIso (LJ.map (cospanMap φ))]
    [IsIso (L.map φ.τ₁)] : S.IsHomotopyCartesian W L LJ ↔ T.IsHomotopyCartesian W L LJ := by
  have h := isHomotopyLimitCone_postcompose_iff_of_isIso W L LJ (cospanMap φ) S.pullbackCone
  rw [postcompose_cospanMap] at h
  exact h.symm.trans (isHomotopyLimitCone_extend_iff_of_isIso W L LJ T.pullbackCone φ.τ₁)

/-- The homotopy cartesian squares are invariant under levelwise weak equivalences of squares. -/
theorem isHomotopyCartesian_iff_of_weakEquivalence (φ : S ⟶ T) (h₁ : W φ.τ₁) (h₂ : W φ.τ₂)
    (h₃ : W φ.τ₃) (h₄ : W φ.τ₄) :
    S.IsHomotopyCartesian W L LJ ↔ T.IsHomotopyCartesian W L LJ := by
  have := Localization.inverts LJ (W.functorCategory WalkingCospan) (cospanMap φ)
    (by rintro (_ | _ | _) <;> assumption)
  have := Localization.inverts L W _ h₁
  exact isHomotopyCartesian_iff_of_isIso W L LJ φ

/-- The homotopy cartesian squares are invariant under isomorphisms of squares. -/
theorem isHomotopyCartesian_iff_of_iso (e : S ≅ T) :
    S.IsHomotopyCartesian W L LJ ↔ T.IsHomotopyCartesian W L LJ := by
  have : IsIso (cospanMap e.hom) := by
    have (j : WalkingCospan) : IsIso ((cospanMap e.hom).app j) := by
      rcases j with (_ | _ | _)
      exacts [inferInstanceAs (IsIso (evaluation₄.map e.hom)),
        inferInstanceAs (IsIso (evaluation₂.map e.hom)),
        inferInstanceAs (IsIso (evaluation₃.map e.hom))]
    exact NatIso.isIso_of_isIso_app _
  have : IsIso e.hom.τ₁ := inferInstanceAs (IsIso (evaluation₁.map e.hom))
  exact isHomotopyCartesian_iff_of_isIso W L LJ e.hom

/-- The equivalence of the walking cospan which exchanges its two sources. -/
private def walkingCospanSwap : WalkingCospan ≌ WalkingCospan :=
  WidePullbackShape.equivalenceOfEquiv _ WalkingPair.swap

private lemma postcompose_whisker_walkingCospanSwap (sq : Square C) :
    (Cone.postcompose (diagramIsoCospan _).hom).obj
      (sq.pullbackCone.whisker walkingCospanSwap.functor) = sq.flip.pullbackCone := by
  refine congrArg (Cone.mk sq.X₁) (NatTrans.ext (funext ?_))
  -- The components of `diagramIsoCospan` are identities by definition.
  rintro (_ | _ | _)
  exacts [(Category.comp_id _).trans sq.fac, Category.comp_id _, Category.comp_id _]

/-- A square is homotopy cartesian if and only if its transpose is. -/
@[simp]
theorem isHomotopyCartesian_flip_iff (sq : Square C) :
    sq.flip.IsHomotopyCartesian W L LJ ↔ sq.IsHomotopyCartesian W L LJ := by
  have h := isHomotopyLimitCone_postcompose_iff_of_isIso W L LJ
    (diagramIsoCospan (walkingCospanSwap.functor ⋙ cospan sq.f₂₄ sq.f₃₄)).hom
    (sq.pullbackCone.whisker walkingCospanSwap.functor)
  rw [postcompose_whisker_walkingCospanSwap] at h
  exact h.trans (isHomotopyLimitCone_whisker_iff W L LJ LJ walkingCospanSwap sq.pullbackCone)

end Cartesian

end CategoryTheory.Square
