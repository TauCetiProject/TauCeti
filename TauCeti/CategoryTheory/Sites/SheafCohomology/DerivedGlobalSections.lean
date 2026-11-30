/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction

/-!
# Derived global sections of abelian sheaves

The constant integral sheaf in degree zero represents derived sections. Shifting and
restricting to degree-zero sheaves recovers ordinary sheaf cohomology.
-/

public section

open CategoryTheory Functor DerivedCategory

namespace CategoryTheory.Sheaf

universe v w

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Derived global sections, before shifting, are represented by the constant integral sheaf
placed in degree zero. -/
noncomputable def derivedGlobalSections :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))))

/-- Derived sections are computed by the coyoneda functor of the constant integral sheaf. -/
theorem derivedGlobalSections_def :
    derivedGlobalSections (J := J) =
      preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))) :=
  (rfl)

/-- Derived sections are homological by representability in the derived category. -/
noncomputable instance : (derivedGlobalSections (J := J)).IsHomological :=
  inferInstanceAs (preadditiveCoyoneda.obj _).IsHomological

/-- Shifting the input defines the degree-indexed derived sections functors. -/
noncomputable instance : (derivedGlobalSections (J := J)).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- On degree-zero objects, shifted derived global sections are ordinary sheaf cohomology. -/
noncomputable def derivedGlobalSectionsSingleIso (p : ℕ) :
    singleFunctor (Sheaf J AddCommGrpCat.{v}) 0 ⋙
        (derivedGlobalSections (J := J)).shift (p : ℤ) ≅
      Abelian.extFunctorObj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) p := by
  let e : (derivedGlobalSections (J := J)).shift (p : ℤ) ≅
      shiftFunctor _ (p : ℤ) ⋙ derivedGlobalSections (J := J) :=
    (derivedGlobalSections (J := J)).isoShift (p : ℤ)
  refine isoWhiskerLeft _ e ≪≫ ?_
  apply Iso.symm
  refine NatIso.ofComponents (fun _ ↦ Abelian.Ext.homAddEquiv.toAddCommGrpIso) ?_
  intro S T f
  ext x
  exact Abelian.Ext.comp_hom x (Abelian.Ext.mk₀ f) (add_zero p) |>.trans <| by
    rw [Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    rfl

variable {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}) [pf.Additive]

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [pb.Additive] [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Derived global sections commute with total derived pushforward when the exact pullback
carries the constant integral sheaf to the constant integral sheaf. -/
noncomputable def derivedPushforwardCompGlobalSectionsIso (n : ℤ) :
    pf.rightDerivedFunctor ⋙ ((derivedGlobalSections (J := J)).shift n) ≅
      (derivedGlobalSections (J := K)).shift n := by
  let Z := (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let Z' := (singleFunctor (Sheaf K AddCommGrpCat.{v}) 0).obj
    ((constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let e : Z' ≅ pb.mapDerivedCategory.obj Z :=
    (singleFunctor _ 0).mapIso c ≪≫ (pb.mapDerivedCategorySingleFunctor 0).symm.app _
  let a := adj.mapDerivedCategoryAdjunction
  let η : pf.rightDerivedFunctor ⋙ (derivedGlobalSections (J := J)) ≅
      preadditiveCoyoneda.obj (Opposite.op (pb.mapDerivedCategory.obj Z)) :=
    NatIso.ofComponents (fun X ↦ (a.homAddEquiv Z X).symm.toAddCommGrpIso) (fun f ↦ by
      ext x
      exact a.homEquiv_naturality_right_symm x f)
  let ζ : pf.rightDerivedFunctor ⋙ (derivedGlobalSections (J := J)) ≅
      derivedGlobalSections (J := K) :=
    η ≪≫ preadditiveCoyoneda.mapIso e.op
  exact isoWhiskerLeft _ ((derivedGlobalSections (J := J)).isoShift n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (pf.rightDerivedFunctor.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ ≪≫
    ((derivedGlobalSections (J := K)).isoShift n).symm

end CategoryTheory.Sheaf
