/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Preservation of path-concatenation comparisons

An implicit double functor preserving chosen horizontal nullary and binary generator composites
together with their comparisons preserves the recursive path-concatenation comparison isomorphisms
and cells `repCompIso` up to endpoint transports and heterogeneous equality.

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

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
