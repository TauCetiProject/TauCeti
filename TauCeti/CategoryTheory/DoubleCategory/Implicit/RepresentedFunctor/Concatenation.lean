/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation
import TauCeti.CategoryTheory.EqToHom

/-!
# Preservation of path-concatenation comparisons

An implicit double functor preserving chosen horizontal nullary and binary generator composites
together with their comparisons preserves the recursive concatenation comparisons `repCompIso`
up to boundary transports.

Applying the horizontal results to the transposed represented functor supplies the vertical
preservation law `map_vertical_repCompIso`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}

namespace ImplicitDoubleFunctor

namespace PreservesHorizontalRepresentation

variable {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the recursive
path-concatenation comparisons up to boundary transports. -/
theorem map_repCompIso {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((hF.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
            (congrArg R₂.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
            (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm) := by
  let H := F.toStrictDoubleFunctor.horizontalGlobularFunctor a c
  let hpq := @Quiver.Path.comp O₁ H₁ a b c p.edge q.edge
  let he := HorizontalGlobular.ext (D := D₂) (F.hMap_comp p.edge q.edge)
  let hmid := HorizontalGlobular.ext (D := D₂)
    ((congrArg₂ (@Quiver.Path.comp O₂ H₂ _ _ _)
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge)).symm
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge)).symm).trans
      ((congrArg₂ (@Quiver.Path.comp O₂ H₂ _ _ _) (F.hMap_toPath (R₁.rep p.edge)).symm
          (F.hMap_toPath (R₁.rep q.edge)).symm).trans
        (F.hMap_comp (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge))
          (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep q.edge))).symm))
  have h1 : H.mapIso (R₁.repIso hpq).symm = eqToIso (congrArg HorizontalGlobular.mk
        ((F.hMap_toPath (R₁.rep hpq)).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
          ((hF.map_rep hpq).trans (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))))) ≪≫
      (R₂.repIso (@Quiver.Path.comp O₂ H₂ _ _ _ (F.hMap p.edge) (F.hMap q.edge))).symm ≪≫
      (eqToIso he).symm := by
    erw [Functor.mapIso_symm, hF.map_repIso, R₂.repIso_congr (F.hMap_comp p.edge q.edge),
      Iso.trans_symm, Iso.trans_symm, Iso.trans_symm, eqToIso_symm, eqToIso_symm,
      Iso.trans_assoc (eqToIso _), ← Iso.trans_assoc (eqToIso _) (eqToIso _), eqToIso_trans]
    rfl
  have h2 : H.mapIso (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)) = eqToIso he ≪≫
      D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge)) ≪≫ eqToIso hmid := by
    erw [F.toStrictDoubleFunctor.map_hCompIso, hF.map_repIso p.edge, hF.map_repIso q.edge,
      D₂.hCompIso_trans, D₂.hCompIso_eqToIso, Iso.trans_assoc (D₂.hCompIso _ _), eqToIso_trans]
  have h3 : H.mapIso (R₁.mulIso (R₁.rep p.edge) (R₁.rep q.edge)) = (eqToIso hmid).symm ≪≫
      R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge)) ≪≫
      eqToIso (HorizontalGlobular.ext ((congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
        ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
          (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm)).trans
        (F.hMap_toPath (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge))).symm)) := by
    erw [hF.map_mulIso, R₂.mulIso_congr (hF.map_rep p.edge) (hF.map_rep q.edge),
      D₂.hCompIso_eqToIso, eqToIso_symm, Iso.trans_assoc (eqToIso _),
      ← Iso.trans_assoc (eqToIso _) (eqToIso _), eqToIso_trans,
      Iso.trans_assoc (R₂.mulIso _ _), eqToIso_trans]
    rfl
  have hpaste : ∀ {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : D₂.HorizontalGlobular (F.obj a) (F.obj c)}
      (hL₁ : x₀ = x₁) (hL₂ : x₁ = x₂) (α₁ : x₂ ≅ x₃) (e₁ : x₄ ≅ x₃)
      (α₂ : x₃ ≅ x₅) (e₂ : x₅ ≅ x₆) (α₃ : x₅ ≅ x₇) (hR₁ : x₇ = x₈) (hR₂ : x₈ = x₉),
      eqToIso hL₁ ≪≫ ((eqToIso hL₂ ≪≫ α₁ ≪≫ e₁.symm) ≪≫ (e₁ ≪≫ α₂ ≪≫ e₂) ≪≫
        (e₂.symm ≪≫ α₃ ≪≫ eqToIso hR₁)) ≪≫ eqToIso hR₂ =
      eqToIso (hL₁.trans hL₂) ≪≫ (α₁ ≪≫ α₂ ≪≫ α₃) ≪≫ eqToIso (hR₁.trans hR₂) := by
    rintro x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ rfl rfl α₁ e₁ α₂ e₂ α₃ rfl rfl
    simp [Iso.trans_assoc]
  apply (D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso_injective
  rw [F.singletonFunctor_mapIso_horizontalGeneratorFunctor, R₁.singletonFunctor_mapIso_repCompIso]
  erw [Functor.mapIso_trans, Functor.mapIso_trans, h1, h2, h3]
  erw [Functor.mapIso_trans, Functor.mapIso_trans, D₂.singletonFunctor_mapIso_eqToIso,
    D₂.singletonFunctor_mapIso_eqToIso, R₂.singletonFunctor_mapIso_repCompIso]
  exact hpaste _ _ _ _ _ _ _ _ _

end PreservesHorizontalRepresentation

end ImplicitDoubleFunctor

namespace RepresentedImplicitDoubleFunctor

variable {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented implicit double functor preserves the horizontal path-concatenation comparisons
up to boundary transports. -/
theorem map_horizontal_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.horizontal.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.horizontal.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
            (congrArg R₂.horizontal.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.horizontal.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.horizontal.mul (F.horizontal.map_rep p.edge)
              (F.horizontal.map_rep q.edge)).symm.trans
            (F.horizontal.map_mul (R₁.horizontal.rep p.edge)
              (R₁.horizontal.rep q.edge)).symm) :=
  F.horizontal.map_repCompIso p q

/-- A represented implicit double functor preserves the vertical path-concatenation comparisons
up to boundary transports, via the transposed horizontal law. -/
theorem map_vertical_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (l : D₁.transpose.HorizontalGlobular a b) (m : D₁.transpose.HorizontalGlobular b c) :
    (F.verticalGeneratorFunctor a c).mapIso (R₁.vertical.repCompIso l m) =
      @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.vertical.map_rep (@Quiver.Path.comp O₁ V₁ a b c l.edge m.edge)).trans
            (congrArg R₂.vertical.rep (F.vMap_comp l.edge m.edge))) ≪≫
        R₂.vertical.repCompIso ⟨F.vMap l.edge⟩ ⟨F.vMap m.edge⟩ ≪≫
        @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.vertical.mul (F.vertical.map_rep l.edge)
              (F.vertical.map_rep m.edge)).symm.trans
            (F.vertical.map_mul (R₁.vertical.rep l.edge)
              (R₁.vertical.rep m.edge)).symm) :=
  F.vertical.map_repCompIso l m

end RepresentedImplicitDoubleFunctor

end TauCeti
