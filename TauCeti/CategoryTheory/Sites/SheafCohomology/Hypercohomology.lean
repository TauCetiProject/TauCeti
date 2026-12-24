/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.Homology.CochainComplex.SingleFunctors
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Hypercohomology of complexes of abelian sheaves

The degree-zero hypercohomology of an object `K` of the derived category of abelian sheaves is
`Hom(ℤ[0], K)`, the morphisms from the constant integral sheaf placed in degree zero. Its shifts
are the higher hypercohomology groups. On degree-zero objects they recover ordinary sheaf
cohomology `Sheaf.functorH`. Along an exact left adjoint with a specified isomorphism between
the constant integral sheaf and its image, they commute with the total right derived functor of
the right adjoint.

At the chain level, Hom from the constant integer sheaf in degree zero is the native global
sections complex, without boundedness or injectivity assumptions. This model is adapted from
Paul-Lez/HodgeConjecture, commit 2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/GlobalSections.lean.
-/

public section

open CategoryTheory Functor DerivedCategory

universe v w

namespace TauCeti.CategoryTheory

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
        (hypercohomology (J := J)).shift (p : ℤ) ≅ Sheaf.functorH J p :=
  isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift (p : ℤ)).symm ≪≫
    (Abelian.extFunctorObjIsoPreadditiveCoyoneda _ p).symm ≪≫ extFunctorObjIsoFunctorH p

/-- The comparison with sheaf cohomology undoes the shift identification and takes the `Ext`
class of the resulting shifted morphism. -/
lemma singleFunctorCompHypercohomologyShiftIso_hom_app_apply (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v})
    (x : ((hypercohomology (J := J)).shift (p : ℤ)).obj ((singleFunctor _ 0).obj F)) :
    (singleFunctorCompHypercohomologyShiftIso p).hom.app F x =
      Abelian.Ext.homAddEquiv.symm
        (((hypercohomology (J := J)).isoShift (p : ℤ)).inv.app _ x) := by
  exact (extFunctorObjIsoFunctorH_hom_app_apply p _).trans
    (Abelian.extFunctorObjIsoPreadditiveCoyoneda_inv_app_apply _ _ _)

/-- The inverse comparison sends a cohomology class to its underlying shifted morphism, followed
by the shift identification. -/
lemma singleFunctorCompHypercohomologyShiftIso_inv_app_apply (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v}) (x : Sheaf.H F p) :
    (singleFunctorCompHypercohomologyShiftIso p).inv.app F x =
      ((hypercohomology (J := J)).isoShift (p : ℤ)).hom.app _ x.hom := by
  exact congrArg (((hypercohomology (J := J)).isoShift (p : ℤ)).hom.app _)
    ((congrArg _ (extFunctorObjIsoFunctorH_inv_app_apply p x)).trans
      (Abelian.extFunctorObjIsoPreadditiveCoyoneda_hom_app_apply _ _ x))

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v})

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [Limits.PreservesFiniteLimits pb] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Hypercohomology commutes with the total derived pushforward when the exact pullback
carries the constant integral sheaf to the constant integral sheaf. -/
noncomputable def rightDerivedFunctorCompHypercohomologyShiftIso (n : ℤ) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    pf.rightDerivedFunctor ⋙ ((hypercohomology (J := J)).shift n) ≅
      (hypercohomology (J := K)).shift n := by
  have := adj.isLeftAdjoint
  have := pb.additive_of_preserves_binary_products
  have := adj.right_adjoint_additive
  let Z := (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let Z' := (singleFunctor (Sheaf K AddCommGrpCat.{v}) 0).obj
    ((constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let e : Z' ≅ pb.mapDerivedCategory.obj Z :=
    (singleFunctor _ 0).mapIso c ≪≫ (pb.mapDerivedCategorySingleFunctor 0).symm.app _
  let a := adj.mapDerivedCategoryAdjunction
  let ζ : pf.rightDerivedFunctor ⋙ (hypercohomology (J := J)) ≅
      hypercohomology (J := K) :=
    a.compPreadditiveCoyonedaObjIso Z ≪≫ preadditiveCoyoneda.mapIso e.op
  exact isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (pf.rightDerivedFunctor.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ ≪≫
    (hypercohomology (J := K)).isoShift n

/-- The comparison undoes the shift identification, commutes the shift past the derived
pushforward, transposes along the derived adjunction, precomposes with the comparison of
constant sheaves and reapplies the shift identification. -/
lemma rightDerivedFunctorCompHypercohomologyShiftIso_hom_app_apply (n : ℤ)
    (X : DerivedCategory (Sheaf K AddCommGrpCat.{v})) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    ∀ y : ((hypercohomology (J := J)).shift n).obj (pf.rightDerivedFunctor.obj X),
    (rightDerivedFunctorCompHypercohomologyShiftIso pf adj c n).hom.app X y =
      ((hypercohomology (J := K)).isoShift n).hom.app X
        (((singleFunctor _ 0).map c.hom ≫ (pb.mapDerivedCategorySingleFunctor 0).inv.app _) ≫
          (adj.mapDerivedCategoryAdjunction.homEquiv _ _).symm
            (((hypercohomology (J := J)).isoShift n).inv.app _ y ≫
              (pf.rightDerivedFunctor.commShiftIso n).inv.app X)) := by
  intro y
  rw [← Adjunction.compPreadditiveCoyonedaObjIso_hom_app_apply]
  -- The rest of the comparison is a composite of isomorphisms that unfolds definitionally.
  rfl

end CategoryTheory.Functor


open CategoryTheory Limits Opposite

universe u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

/-- The Hom complex from the constant integer sheaf in degree zero is the complex of
global sections, lifted to the universe of sheaf morphisms. This holds for every complex. -/
noncomputable def homComplexConstantIntegersIsoΓ
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
          ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K ≅
      (Functor.mapHomologicalComplex
        (Sheaf.Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u}) (.up ℤ)).obj K :=
  CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K ≪≫
    (NatIso.mapHomologicalComplex (J.constantIntegersPreadditiveCoyonedaIsoΓ) (.up ℤ)).app K

/-- On cochains, the comparison takes the degree-zero source component and evaluates
its adjoint at the integer one. -/
@[simp]
lemma homComplexConstantIntegersIsoΓ_hom_f_apply
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
        ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    DFunLike.coe
      (F := CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
          ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n →+
        ULift.{u} ((Sheaf.Γ J AddCommGrpCat.{w}).obj (K.X n)))
      ((J.homComplexConstantIntegersIsoΓ K).hom.f n).hom z =
      ULift.up (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
  -- The mapped natural iso and the complex iso use different bundled projections. Expose
  -- their degreewise composite to apply the two component equations.
  change (J.constantIntegersPreadditiveCoyonedaIsoΓ).hom.app (K.X n)
    ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K).hom.f n z) = _
  exact (congrArg
    (fun f : _ ⟶ K.X n ↦ (J.constantIntegersPreadditiveCoyonedaIsoΓ).hom.app (K.X n) f)
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply _ K n z)).trans
      (J.constantIntegersPreadditiveCoyonedaIsoΓ_hom_app_apply (K.X n)
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z))

/-- The sheaf comparison commutes with postcomposition by morphisms of complexes. -/
lemma homComplexConstantIntegersIsoΓ_hom_f_naturality
    (K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (g : K ⟶ L) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
        ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    (((Functor.mapHomologicalComplex
      (Sheaf.Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u}) (.up ℤ)).map g).f n).hom
        (((J.homComplexConstantIntegersIsoΓ K).hom.f n).hom z) =
      ((J.homComplexConstantIntegersIsoΓ L).hom.f n).hom
        (z.comp (.ofHom g) (add_zero n)) := by
  change ((Sheaf.Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u}).map (g.f n)).hom
    (((J.homComplexConstantIntegersIsoΓ K).hom.f n).hom z) = _
  have hK := J.homComplexConstantIntegersIsoΓ_hom_f_apply K n z
  have hL := J.homComplexConstantIntegersIsoΓ_hom_f_apply L n
    (z.comp (.ofHom g) (add_zero n))
  have hSingle :
      CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)
          (z.comp (.ofHom g) (add_zero n)) =
        CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n := by
    have h := CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z) (zero_add n) g
    simpa using
      (congrArg (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)) h).symm
  have hAdj :
      (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z)) ≫
        (Sheaf.Γ J AddCommGrpCat.{w}).map (g.f n)) (ULift.up 1) =
      ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)
          (z.comp (.ofHom g) (add_zero n)))) (ULift.up 1) := by
    rw [← Adjunction.homEquiv_naturality_right,
      ← hSingle]
  have hPost :
      ULift.up.{u, w} (((Sheaf.Γ J AddCommGrpCat.{w}).map (g.f n)).hom
        (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1))) =
        ULift.up.{u, w} ((((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
            (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z)) ≫
          (Sheaf.Γ J AddCommGrpCat.{w}).map (g.f n)) (ULift.up 1)) := by
    rfl
  exact
    ((((congrArg
      (((Sheaf.Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u}).map (g.f n)).hom)
      hK).trans hPost).trans (congrArg ULift.up hAdj)).trans hL.symm)

/-- The inverse comparison turns a section into the cochain supported on the degree-zero
source term, via the constant-sheaf adjunction. -/
@[simp]
lemma homComplexConstantIntegersIsoΓ_inv_f_apply
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (n : ℤ)
    (s : ULift.{u} ((Sheaf.Γ J AddCommGrpCat.{w}).obj (K.X n))) :
    DFunLike.coe
      (F := ULift.{u} ((Sheaf.Γ J AddCommGrpCat.{w}).obj (K.X n)) →+
        CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
            ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n)
      ((J.homComplexConstantIntegersIsoΓ K).inv.f n).hom s =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _).symm
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down)) (zero_add n) := by
  -- The inverse of the composite is projected through the mapped natural iso; expose its
  -- degreewise composite before using the component equations.
  change (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K).inv.f n
    ((J.constantIntegersPreadditiveCoyonedaIsoΓ).inv.app (K.X n) s) = _
  exact (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply _ K n
    ((J.constantIntegersPreadditiveCoyonedaIsoΓ).inv.app (K.X n) s)).trans
      (congrArg (fun f ↦ CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n))
        (J.constantIntegersPreadditiveCoyonedaIsoΓ_inv_app_apply (K.X n) s))

end CategoryTheory.GrothendieckTopology
