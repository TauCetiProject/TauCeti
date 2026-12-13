/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory

/-!
# Preservation of path-concatenation comparisons

An implicit double functor preserving chosen horizontal nullary and binary generator composites
together with their comparisons preserves the recursive path-concatenation comparison isomorphisms
and cells `repCompIso` and right-associated triple reductions `rightReductionIso` up to endpoint
transports and heterogeneous equality. Forwarding lemmas expose both the horizontal and vertical
preservations for `RepresentedImplicitDoubleFunctor`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
private theorem map_hComp_repIso_hom_heq {a b c : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ b c) :
    F.map (D₁.hCompIso (R₁.repIso p) (R₁.repIso q)).hom.cell ≍
      (D₂.hCompIso (R₂.repIso (F.hMap p)) (R₂.repIso (F.hMap q))).hom.cell := by
  rw [D₁.hCompIso_hom_cell, D₂.hCompIso_hom_cell, F.toStrictDoubleFunctor.map_hComp]
  refine (Cell.cast_heq ..).trans
    (D₂.toDoubleCategoryStruct.hComp_heq rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
      (heq_of_eq ((F.hMap_toPath (R₁.rep p)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))))
      (heq_of_eq ((F.hMap_toPath (R₁.rep q)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q))))
      (heq_of_eq (F.vMap_id a)) (heq_of_eq (F.vMap_id b)) (heq_of_eq (F.vMap_id c)) ?_ ?_)
  · exact (heq_of_eq (hF.map_repIso_hom p)).trans (Cell.cast_heq ..)
  · exact (heq_of_eq (hF.map_repIso_hom q)).trans (Cell.cast_heq ..)

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the forward
path-concatenation comparison cell `repCompIso` up to heterogeneous equality. -/
theorem map_repCompIso_hom_heq {a b c : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ b c) :
    F.map (R₁.repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      (R₂.repCompIso ⟨F.hMap p⟩ ⟨F.hMap q⟩).hom.hom.cell := by
  have hinv_eq := congrArg HorizontalGlobular.Hom.cell
    (hF.map_repIso_inv (@Quiver.Path.comp O₁ H₁ a b c p q))
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_cell] at hinv_eq
  have hinv : F.map (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p q)).inv.cell ≍
      (R₂.repIso (@Quiver.Path.comp O₂ H₂ (F.obj a) (F.obj b) (F.obj c)
        (F.hMap p) (F.hMap q))).inv.cell :=
    (Cell.cast_heq ..).symm.trans
      ((heq_of_eq hinv_eq).trans ((Cell.cast_heq ..).trans
        (congr_arg_heq (fun r ↦ (R₂.repIso r).inv.cell) (F.hMap_comp p q))))
  have hmul : F.map (R₁.mulIso (R₁.rep p) (R₁.rep q)).hom.cell ≍
      (R₂.mulIso (R₂.rep (F.hMap p)) (R₂.rep (F.hMap q))).hom.cell :=
    (heq_of_eq (hF.map_mulIso_hom (R₁.rep p) (R₁.rep q))).trans
      ((Cell.cast_heq ..).trans
        (R₂.mulIso_hom_cell_congr_heq rfl rfl rfl
          (heq_of_eq (hF.map_rep p)) (heq_of_eq (hF.map_rep q))))
  rw [HorizontalRepresentation.repCompIso_hom_hom, HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  refine F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p q)).inv
    ((D₁.hCompIso (R₁.repIso p) (R₁.repIso q)).hom ≫
      (R₁.mulIso (R₁.rep p) (R₁.rep q)).hom)
    (R₂.repIso (@Quiver.Path.comp O₂ H₂ (F.obj a) (F.obj b) (F.obj c)
      (F.hMap p) (F.hMap q))).inv
    ((D₂.hCompIso (R₂.repIso (F.hMap p)) (R₂.repIso (F.hMap q))).hom ≫
      (R₂.mulIso (R₂.rep (F.hMap p)) (R₂.rep (F.hMap q))).hom)
    (by simp [hF.map_rep])
    (by simp)
    (by simp [hF.map_rep, hF.map_mul]) hinv ?_
  exact F.toStrictDoubleFunctor.map_horizontalGlobular_comp_cell_heq
    (D₁.hCompIso (R₁.repIso p) (R₁.repIso q)).hom
    (R₁.mulIso (R₁.rep p) (R₁.rep q)).hom
    (D₂.hCompIso (R₂.repIso (F.hMap p)) (R₂.repIso (F.hMap q))).hom
    (R₂.mulIso (R₂.rep (F.hMap p)) (R₂.rep (F.hMap q))).hom
    (by simp)
    (by simp [hF.map_rep])
    (by simp [hF.map_rep, hF.map_mul]) (hF.map_hComp_repIso_hom_heq p q) hmul

include hF in
/-- Preservation of the path-concatenation comparison `repCompIso` as an isomorphism in the
horizontal globular category, flanked by the endpoint transports identifying the mapped
representing generators. -/
theorem map_repCompIso {a b c : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ b c) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
        ((D₁.singletonFunctor a c).mapIso (R₁.repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ a b c p q))).trans
            ((congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
                (hF.map_rep (@Quiver.Path.comp O₁ H₁ a b c p q))).trans
              (congrArg (fun r ↦ @Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep r))
                (F.hMap_comp p q))))) ≪≫
        (D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
          (R₂.repCompIso ⟨F.hMap p⟩ ⟨F.hMap q⟩) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.mul (R₁.rep p) (R₁.rep q))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((hF.map_mul (R₁.rep p) (R₁.rep q)).trans
                (congrArg₂ R₂.mul (hF.map_rep p) (hF.map_rep q))))).symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
  exact eq_of_heq ((Cell.cast_heq ..).trans
    ((hF.map_repCompIso_hom_heq p q).trans (Cell.cast_heq ..).symm))

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the inverse
path-concatenation comparison cell `repCompIso` up to heterogeneous equality. -/
theorem map_repCompIso_inv_heq {a b c : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ b c) :
    F.map (R₁.repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell ≍
      (R₂.repCompIso ⟨F.hMap p⟩ ⟨F.hMap q⟩).inv.hom.cell := by
  have h := congrArg (fun e ↦ e.inv.cell) (hF.map_repCompIso p q)
  simp only [Functor.mapIso_inv, inducedFunctor_map, Iso.trans_inv, eqToIso.inv,
    Category.assoc, HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at h
  exact (Cell.cast_heq ..).symm.trans ((heq_of_eq h).trans (Cell.cast_heq ..))

include hF in
/-- Preservation of the right-associated triple reduction `rightReductionIso` as an isomorphism in
the horizontal globular category, flanked by endpoint transports. -/
theorem map_rightReductionIso {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a d).mapIso
        (R₁.rightReductionIso f g h) =
      eqToIso (congrArg HorizontalGlobular.mk (by simp [Quiver.Hom.toPath])) ≪≫
        R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.mul f (R₁.mul g h))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((hF.map_mul f (R₁.mul g h)).trans
                (congrArg (R₂.mul (F.hGenerator f)) (hF.map_mul g h))))).symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom,
    HorizontalRepresentation.rightReductionIso_hom]
  -- Unfold the horizontal globular functor cell wrapper and equality-transport boundary casts.
  erw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  exact eq_of_heq ((Cell.cast_heq ..).trans
    ((hF.map_rightReduction_heq f g h).trans (Cell.cast_heq ..).symm))

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the inverse
right-associated triple reduction cell up to heterogeneous equality. -/
theorem map_rightReductionIso_inv_heq {a b c d : O₁}
    (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) (h : @Quiver.Hom O₁ H₁ c d) :
    F.map (R₁.rightReductionIso f g h).inv.cell ≍
      (R₂.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h)).inv.cell := by
  have hinv := congrArg (fun e ↦ e.inv.cell) (hF.map_rightReductionIso f g h)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at hinv
  exact (Cell.cast_heq ..).symm.trans ((heq_of_eq hinv).trans (Cell.cast_heq ..))

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented implicit double functor preserves the horizontal path-concatenation comparison
`repCompIso` as an isomorphism in the horizontal globular category. -/
theorem map_horizontal_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (p : @Quiver.Path O₁ H₁ a b) (q : @Quiver.Path O₁ H₁ b c) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
        ((D₁.singletonFunctor a c).mapIso (R₁.horizontal.repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.horizontal.rep (@Quiver.Path.comp O₁ H₁ a b c p q))).trans
            ((congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
                (F.horizontal.map_rep (@Quiver.Path.comp O₁ H₁ a b c p q))).trans
              (congrArg (fun r ↦ @Quiver.Hom.toPath O₂ H₂ _ _ (R₂.horizontal.rep r))
                (F.hMap_comp p q))))) ≪≫
        (D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
          (R₂.horizontal.repCompIso ⟨F.hMap p⟩ ⟨F.hMap q⟩) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.horizontal.mul (R₁.horizontal.rep p) (R₁.horizontal.rep q))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((F.horizontal.map_mul (R₁.horizontal.rep p) (R₁.horizontal.rep q)).trans
                (congrArg₂ R₂.horizontal.mul (F.horizontal.map_rep p)
                  (F.horizontal.map_rep q))))).symm) :=
  F.horizontal.map_repCompIso p q

/-- A represented implicit double functor preserves the vertical path-concatenation comparison
`repCompIso` as an isomorphism in the vertical globular category. -/
theorem map_vertical_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (l : @Quiver.Path O₁ V₁ a b) (m : @Quiver.Path O₁ V₁ b c) :
    (F.toStrictDoubleFunctor.verticalGlobularFunctor a c).mapIso
        ((D₁.transpose.singletonFunctor a c).mapIso (R₁.vertical.repCompIso ⟨l⟩ ⟨m⟩)) =
      eqToIso (congrArg HorizontalGlobular.mk
          ((F.vMap_toPath (R₁.vertical.rep (@Quiver.Path.comp O₁ V₁ a b c l m))).trans
            ((congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
                (F.vertical.map_rep (@Quiver.Path.comp O₁ V₁ a b c l m))).trans
              (congrArg (fun r ↦ @Quiver.Hom.toPath O₂ V₂ _ _ (R₂.vertical.rep r))
                (F.vMap_comp l m))))) ≪≫
        (D₂.transpose.singletonFunctor (F.obj a) (F.obj c)).mapIso
          (R₂.vertical.repCompIso ⟨F.vMap l⟩ ⟨F.vMap m⟩) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.vMap_toPath (R₁.vertical.mul (R₁.vertical.rep l) (R₁.vertical.rep m))).trans
            (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
              ((F.vertical.map_mul (R₁.vertical.rep l) (R₁.vertical.rep m)).trans
                (congrArg₂ R₂.vertical.mul (F.vertical.map_rep l)
                  (F.vertical.map_rep m))))).symm) :=
  F.vertical.map_repCompIso l m

/-- A represented implicit double functor preserves the horizontal right-associated triple
reduction `rightReductionIso`. -/
theorem map_horizontal_rightReductionIso (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c d : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c)
    (h : @Quiver.Hom O₁ H₁ c d) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a d).mapIso
        (R₁.horizontal.rightReductionIso f g h) =
      eqToIso (congrArg HorizontalGlobular.mk (by simp [Quiver.Hom.toPath])) ≪≫
        R₂.horizontal.rightReductionIso (F.hGenerator f) (F.hGenerator g) (F.hGenerator h) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.hMap_toPath (R₁.horizontal.mul f (R₁.horizontal.mul g h))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((F.horizontal.map_mul f (R₁.horizontal.mul g h)).trans
                (congrArg (R₂.horizontal.mul (F.hGenerator f))
                  (F.horizontal.map_mul g h))))).symm) :=
  F.horizontal.map_rightReductionIso f g h

/-- A represented implicit double functor preserves the vertical right-associated triple
reduction `rightReductionIso`. -/
theorem map_vertical_rightReductionIso (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c d : O₁} (l : @Quiver.Hom O₁ V₁ a b) (m : @Quiver.Hom O₁ V₁ b c)
    (n : @Quiver.Hom O₁ V₁ c d) :
    (F.toStrictDoubleFunctor.verticalGlobularFunctor a d).mapIso
        (R₁.vertical.rightReductionIso l m n) =
      eqToIso (congrArg HorizontalGlobular.mk (by simp [Quiver.Hom.toPath])) ≪≫
        R₂.vertical.rightReductionIso (F.vGenerator l) (F.vGenerator m) (F.vGenerator n) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk
          ((F.vMap_toPath (R₁.vertical.mul l (R₁.vertical.mul m n))).trans
            (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
              ((F.vertical.map_mul l (R₁.vertical.mul m n)).trans
                (congrArg (R₂.vertical.mul (F.vGenerator l))
                  (F.vertical.map_mul m n))))).symm) :=
  F.vertical.map_rightReductionIso l m n

end TauCeti.RepresentedImplicitDoubleFunctor
