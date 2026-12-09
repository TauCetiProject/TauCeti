/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Preservation of path-concatenation comparisons

An implicit double functor preserving chosen horizontal nullary and binary generator composites
together with their comparisons commutes with the recursive path reduction functor `repFunctor`
via a canonical natural isomorphism `repFunctorComparison`, and preserves the recursive
concatenation comparisons `repCompIso` up to boundary transports.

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
private theorem map_repIso_inv_cell_heq {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    F.toStrictDoubleFunctor.map (R₁.repIso p).inv.cell ≍
      (R₂.repIso (F.hMap p)).inv.cell := by
  have h := congrArg (fun g ↦ g.cell) (hF.map_repIso_inv p)
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_cell] at h
  exact (Cell.cast_heq _ _ _ _ _).symm.trans ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _))

include hF in
private theorem repFunctorComparison_naturality {a b : O₁}
    {p q : D₁.HorizontalGlobular a b} (α : p ⟶ q) :
    ((R₁.repFunctor a b ⋙ F.horizontalGeneratorFunctor a b).map α) ≫
        (@eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
          (hF.map_rep q.edge)) =
      (@eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
          (hF.map_rep p.edge)) ≫
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
          R₂.repFunctor (F.obj a) (F.obj b)).map α) := by
  have hmid :
      F.toStrictDoubleFunctor.map α.cell ≍
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α).cell := by
    rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
    exact (Cell.cast_heq _ _ _ _ _).symm
  have hhom :
      F.toStrictDoubleFunctor.map (R₁.repIso q.edge).hom.cell ≍
        (R₂.repIso (F.hMap q.edge)).hom.cell :=
    (heq_of_eq (hF.map_repIso_hom q.edge)).trans (Cell.cast_heq _ _ _ _ _)
  have hcomp :
      F.toStrictDoubleFunctor.map ((R₁.repIso p.edge).inv ≫ α ≫ (R₁.repIso q.edge).hom).cell ≍
        ((R₂.repIso (F.hMap p.edge)).inv ≫
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α ≫
            (R₂.repIso (F.hMap q.edge)).hom).cell := by
    refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
      (by simp [hF.map_rep]) rfl (by simp [hF.map_rep]) (hF.map_repIso_inv_cell_heq p.edge) ?_
    refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
      rfl rfl (by simp [hF.map_rep]) hmid hhom
  have hcompR : ∀ {x y z : D₂.HorizontalGenerator (F.obj a) (F.obj b)}
      (f : x ⟶ y) (h : y = z), (f ≫ eqToHom h).hom.cell ≍ f.hom.cell := by
    rintro x y z f rfl; simp
  have hcompL : ∀ {x y z : D₂.HorizontalGenerator (F.obj a) (F.obj b)}
      (h : x = y) (f : y ⟶ z), (eqToHom h ≫ f).hom.cell ≍ f.hom.cell := by
    rintro x y z rfl f; simp
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  refine eq_of_heq ((hcompR _ _).trans (HEq.trans ?_ (hcompL _ _).symm))
  dsimp only [Functor.comp_map]
  rw [F.horizontalGeneratorFunctor_map_hom_cell, R₁.repFunctor_map_hom α,
    R₂.repFunctor_map_hom ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)]
  exact (Cell.cast_heq _ _ _ _ _).trans hcomp

include hF in
/-- A functor preserving a horizontal representation commutes with the recursive path
reduction functor via the equality of mapped representing generators. -/
def repFunctorComparison (a b : O₁) :
    R₁.repFunctor a b ⋙ F.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.repFunctor (F.obj a) (F.obj b) :=
  NatIso.ofComponents
    (fun p ↦ @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
      (hF.map_rep p.edge))
    (fun α ↦ hF.repFunctorComparison_naturality α)

@[simp]
theorem repFunctorComparison_hom_app (a b : O₁) (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).hom.app p =
      @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
        (hF.map_rep p.edge) :=
  (rfl)

@[simp]
theorem repFunctorComparison_inv_app (a b : O₁) (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).inv.app p =
      @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
        (hF.map_rep p.edge).symm :=
  (rfl)

include hF in
private theorem map_repCompIso_hom_cell_heq {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    F.toStrictDoubleFunctor.map (R₁.repCompIso p q).hom.hom.cell ≍
      (R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom.hom.cell := by
  have hcInv : ∀ {x y : @Quiver.Path O₂ H₂ (F.obj a) (F.obj c)}, x = y →
      (R₂.repIso x).inv.cell ≍ (R₂.repIso y).inv.cell := by
    rintro x y rfl; rfl
  have hinv := (hF.map_repIso_inv_cell_heq (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
    (hcInv (F.hMap_comp p.edge q.edge))
  have hhc :
      F.toStrictDoubleFunctor.map (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)).hom.cell ≍
        (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom.cell := by
    rw [D₁.hCompIso_hom_cell, D₂.hCompIso_hom_cell, F.toStrictDoubleFunctor.map_hComp]
    refine (Cell.cast_heq _ _ _ _ _).trans (D₂.hComp_heq rfl rfl rfl rfl rfl rfl
      (by simp) (by simp)
      (by simp [hF.map_rep]) (by simp [hF.map_rep])
      (by simp) (by simp) (by simp) ?_ ?_)
    · exact (heq_of_eq (hF.map_repIso_hom p.edge)).trans (Cell.cast_heq _ _ _ _ _)
    · exact (heq_of_eq (hF.map_repIso_hom q.edge)).trans (Cell.cast_heq _ _ _ _ _)
  have hmul :
      F.toStrictDoubleFunctor.map (R₁.mulIso (R₁.rep p.edge) (R₁.rep q.edge)).hom.cell ≍
        (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom.cell := by
    have hcMul : ∀ {f₁ f₂ : D₂.HorizontalGenerator (F.obj a) (F.obj b)}
        {g₁ g₂ : D₂.HorizontalGenerator (F.obj b) (F.obj c)}, f₁ = f₂ → g₁ = g₂ →
        (R₂.mulIso f₁ g₁).hom.cell ≍ (R₂.mulIso f₂ g₂).hom.cell := by
      rintro f₁ f₂ g₁ g₂ rfl rfl; rfl
    exact (heq_of_eq (hF.map_mulIso_hom (R₁.rep p.edge) (R₁.rep q.edge))).trans
      ((Cell.cast_heq _ _ _ _ _).trans (hcMul (hF.map_rep p.edge) (hF.map_rep q.edge)))
  rw [R₁.repCompIso_hom_hom p q,
    R₂.repCompIso_hom_hom ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩]
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
    (by simp [hF.map_rep]) (F.hMap_comp p.edge q.edge)
    (by simp [hF.map_rep, hF.map_mul]) hinv ?_
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq _ _ _ _
    (F.hMap_comp p.edge q.edge) (by simp [hF.map_rep])
    (by simp [hF.map_rep, hF.map_mul]) hhc hmul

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
  apply Iso.ext
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  have hgen : ∀ {x y : D₂.HorizontalGenerator (F.obj a) (F.obj c)} (h : x = y),
      (@eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance x y h).hom =
        eqToHom (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) h)) :=
    fun h ↦ congrArg Iso.hom (D₂.singletonFunctor_mapIso_eqToIso h)
  simp only [Functor.mapIso_hom, Iso.trans_hom, InducedCategory.comp_hom, eqToIso.hom, hgen,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  rw [F.horizontalGeneratorFunctor_map_hom_cell]
  exact eq_of_heq ((Cell.cast_heq _ _ _ _ _).trans
    ((hF.map_repCompIso_hom_cell_heq p q).trans (Cell.cast_heq _ _ _ _ _).symm))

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
