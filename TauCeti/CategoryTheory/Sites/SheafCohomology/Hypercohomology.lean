/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction

/-!
# Hypercohomology of complexes of abelian sheaves

The degree-zero hypercohomology of an object `K` of the derived category of abelian sheaves is
`Hom(ℤ[0], K)`, the morphisms from the constant integral sheaf placed in degree zero. Its shifts
are the higher hypercohomology groups. On degree-zero objects they recover ordinary sheaf
cohomology, and along an exact left adjoint carrying the constant integral sheaf to the constant
integral sheaf they commute with the total right derived functor of its right adjoint.
-/

public section

open CategoryTheory Functor DerivedCategory

namespace CategoryTheory.Sheaf

universe v w

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Degree-zero hypercohomology, the functor `Hom(ℤ[0], -)` on the derived category of abelian
sheaves. Its shifts `(hypercohomology (J := J)).shift n` are the higher hypercohomology groups. -/
noncomputable abbrev hypercohomology :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))))

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- On degree-zero objects, degree-`p` hypercohomology is ordinary sheaf cohomology. -/
noncomputable def singleFunctorCompHypercohomologyShiftIso (p : ℕ) :
    singleFunctor (Sheaf J AddCommGrpCat.{v}) 0 ⋙
        (hypercohomology (J := J)).shift (p : ℤ) ≅
      Abelian.extFunctorObj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) p :=
  isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift (p : ℤ)) ≪≫
    (Abelian.extFunctorObjIsoPreadditiveCoyoneda _ p).symm

variable {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v})

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [pb.Additive] [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Hypercohomology commutes with the total derived pushforward when the exact pullback
carries the constant integral sheaf to the constant integral sheaf. -/
noncomputable def rightDerivedFunctorCompHypercohomologyShiftIso (n : ℤ) :
    letI := adj.right_adjoint_additive
    pf.rightDerivedFunctor ⋙ ((hypercohomology (J := J)).shift n) ≅
      (hypercohomology (J := K)).shift n := by
  letI := adj.right_adjoint_additive
  let Z := (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let Z' := (singleFunctor (Sheaf K AddCommGrpCat.{v}) 0).obj
    ((constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let e : Z' ≅ pb.mapDerivedCategory.obj Z :=
    (singleFunctor _ 0).mapIso c ≪≫ (pb.mapDerivedCategorySingleFunctor 0).symm.app _
  let a := adj.mapDerivedCategoryAdjunction
  let η : pf.rightDerivedFunctor ⋙ (hypercohomology (J := J)) ≅
      preadditiveCoyoneda.obj (Opposite.op (pb.mapDerivedCategory.obj Z)) :=
    NatIso.ofComponents (fun X ↦ (a.homAddEquiv Z X).symm.toAddCommGrpIso) (fun f ↦ by
      ext x
      exact a.homEquiv_naturality_right_symm x f)
  let ζ : pf.rightDerivedFunctor ⋙ (hypercohomology (J := J)) ≅
      hypercohomology (J := K) :=
    η ≪≫ preadditiveCoyoneda.mapIso e.op
  exact isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (pf.rightDerivedFunctor.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ ≪≫
    ((hypercohomology (J := K)).isoShift n).symm

end CategoryTheory.Sheaf
