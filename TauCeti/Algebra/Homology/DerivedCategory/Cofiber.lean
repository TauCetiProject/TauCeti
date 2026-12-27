/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# The cofiber of a natural transformation of exact functors on derived categories

A natural transformation `τ : F ⟶ G` of exact functors `C₁ ⥤ C₂` between abelian categories
induces Mathlib's natural transformation `τ.mapDerivedCategory : F' ⟶ G'` of the derived functors
`D(C₁) ⥤ D(C₂)`. Cones in a triangulated category are not functorial, but here the cofiber of
`τ.mapDerivedCategory` can be chosen functorially: on a complex `K` it is the mapping cone of the
map of complexes `F(K) ⟶ G(K)`, which sends quasi-isomorphisms to quasi-isomorphisms and so
descends to the functor `CategoryTheory.NatTrans.derivedCofiber τ : D(C₁) ⥤ D(C₂)`.

The inclusion into the mapping cone and the third morphism of the mapping cone triangle descend to
natural transformations `CategoryTheory.NatTrans.derivedCofiberπ τ : G' ⟶ τ.derivedCofiber` and
`CategoryTheory.NatTrans.derivedCofiberδ τ : τ.derivedCofiber ⟶ F' ⋙ [1]`. The resulting functorial
triangles `F'(K) ⟶ G'(K) ⟶ τ.derivedCofiber(K) ⟶ F'(K)[1]`
(`CategoryTheory.NatTrans.derivedCofiberTriangle`) are distinguished
(`CategoryTheory.NatTrans.derivedCofiberTriangle_obj_distinguished`). Hence the cofiber vanishes
exactly when `τ.mapDerivedCategory` is an isomorphism, and `derivedCofiberπ` (respectively
`derivedCofiberδ`) is an isomorphism exactly when `F'(K)` (respectively `G'(K)`) vanishes.

For instance, the transition maps of filtered objects give the graded pieces of the filtered
derived category.
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w₁ w₂

namespace CategoryTheory.NatTrans

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)

omit [HasDerivedCategory.{w₁} C₁] in
/-- The mapping cones of the maps of complexes `F(K) ⟶ G(K)` induced by `τ` send
quasi-isomorphisms to quasi-isomorphisms. -/
private lemma isInvertedBy_derivedCofiber :
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)).IsInvertedBy
      ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).mappingConeFunctor ⋙
        DerivedCategory.Q) := by
  intro K L f hf
  have : QuasiIso f := hf
  rw [Functor.comp_map, isIso_Q_map_iff_quasiIso, NatTrans.mappingConeFunctor_map]
  exact CochainComplex.mappingCone.quasiIso_map _ _ _ _
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).naturality f).symm

/-- The cofiber of the natural transformation `τ.mapDerivedCategory : F' ⟶ G'` of derived
functors: on a complex `K` it is the mapping cone of the map `F(K) ⟶ G(K)` induced by `τ`
(`CategoryTheory.NatTrans.derivedCofiberFactors`). -/
def derivedCofiber : DerivedCategory C₁ ⥤ DerivedCategory C₂ :=
  Localization.lift _ (isInvertedBy_derivedCofiber τ) DerivedCategory.Q

/-- On a complex `K`, the cofiber of `τ.mapDerivedCategory` is the mapping cone of the map
`F(K) ⟶ G(K)` induced by `τ`. -/
def derivedCofiberFactors :
    DerivedCategory.Q (C := C₁) ⋙ τ.derivedCofiber ≅
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).mappingConeFunctor ⋙
        DerivedCategory.Q :=
  Localization.fac _ (isInvertedBy_derivedCofiber τ) (DerivedCategory.Q (C := C₁))

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).mappingConeFunctor ⋙
      DerivedCategory.Q) τ.derivedCofiber :=
  ⟨τ.derivedCofiberFactors⟩

/-- The component of `CategoryTheory.NatTrans.derivedCofiberFactors` at a complex `K`. -/
def derivedCofiberObjQObjIso (K : CochainComplex C₁ ℤ) :
    τ.derivedCofiber.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCone
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)) :=
  τ.derivedCofiberFactors.app K

/-- The inclusions of `G(K)` into the mapping cones of the maps `F(K) ⟶ G(K)`, as a natural
transformation. -/
private def inrComplex : G.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).mappingConeFunctor where
  app K := CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex τ _).app K)
  naturality _ _ f := (CochainComplex.mappingCone.triangleMap _ _ _ _
    ((NatTrans.mapHomologicalComplex τ _).naturality f).symm).comm₂.symm

/-- The third morphisms of the mapping cone triangles of the maps `F(K) ⟶ G(K)`, in the derived
category, as a natural transformation. -/
private def deltaComplex :
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).mappingConeFunctor ⋙
        DerivedCategory.Q ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        shiftFunctor _ (1 : ℤ) where
  app K := (DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle ((NatTrans.mapHomologicalComplex τ _).app K))).mor₃
  naturality _ _ f := (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap
    _ _ _ _ ((NatTrans.mapHomologicalComplex τ _).naturality f).symm)).comm₃.symm

/-- The map `G'(K) ⟶ τ.derivedCofiber(K)` to the cofiber. -/
def derivedCofiberπ : G.mapDerivedCategory ⟶ τ.derivedCofiber :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _
    (Functor.whiskerRight (inrComplex τ) DerivedCategory.Q)

/-- The connecting map `τ.derivedCofiber(K) ⟶ F'(K)[1]`. -/
def derivedCofiberδ : τ.derivedCofiber ⟶ F.mapDerivedCategory ⋙ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _ (deltaComplex τ)

/-- On a complex, `derivedCofiberπ` is the inclusion into the mapping cone. -/
@[reassoc]
lemma derivedCofiberπ_app_Q_obj (K : CochainComplex C₁ ℤ) :
    τ.derivedCofiberπ.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
        (CochainComplex.mappingCone.inr ((NatTrans.mapHomologicalComplex τ _).app K)) ≫
          (τ.derivedCofiberObjQObjIso K).inv :=
  Localization.liftNatTrans_app ..

/-- On a complex, `derivedCofiberδ` is the third morphism of the mapping cone triangle. -/
@[reassoc]
lemma derivedCofiberδ_app_Q_obj (K : CochainComplex C₁ ℤ) :
    τ.derivedCofiberδ.app (DerivedCategory.Q.obj K) =
      (τ.derivedCofiberObjQObjIso K).hom ≫ (DerivedCategory.Q.mapTriangle.obj
        (CochainComplex.mappingCone.triangle ((NatTrans.mapHomologicalComplex τ _).app K))).mor₃ ≫
          (F.mapDerivedCategoryFactors.inv.app K)⟦(1 : ℤ)⟧' :=
  Localization.liftNatTrans_app ..

/-- The triangle `F'(K) ⟶ G'(K) ⟶ τ.derivedCofiber(K) ⟶ F'(K)[1]`, as a functor of `K`. It is
distinguished (`CategoryTheory.NatTrans.derivedCofiberTriangle_obj_distinguished`). -/
@[expose, simps!]
def derivedCofiberTriangle : DerivedCategory C₁ ⥤ Triangle (DerivedCategory C₂) :=
  Triangle.functorMk τ.mapDerivedCategory τ.derivedCofiberπ τ.derivedCofiberδ

/-- On a complex `K`, the cofiber triangle is the image of the mapping cone triangle of the map
`F(K) ⟶ G(K)`. -/
def derivedCofiberTriangleObjQObjIso (K : CochainComplex C₁ ℤ) :
    τ.derivedCofiberTriangle.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.mapTriangle.obj
        (CochainComplex.mappingCone.triangle ((NatTrans.mapHomologicalComplex τ _).app K)) :=
  Triangle.isoMk _ _ (F.mapDerivedCategoryFactors.app K) (G.mapDerivedCategoryFactors.app K)
    (τ.derivedCofiberObjQObjIso K)
    (by simp [derivedCofiberTriangle, NatTrans.mapDerivedCategory_app_Q_obj])
    (by simp [derivedCofiberTriangle, derivedCofiberπ_app_Q_obj])
    (by simp [derivedCofiberTriangle, derivedCofiberδ_app_Q_obj, ← Functor.map_comp])

/-- The triangle `F'(K) ⟶ G'(K) ⟶ τ.derivedCofiber(K) ⟶ F'(K)[1]` is distinguished. -/
lemma derivedCofiberTriangle_obj_distinguished (K : DerivedCategory C₁) :
    τ.derivedCofiberTriangle.obj K ∈ distTriang _ :=
  isomorphic_distinguished _ (isomorphic_distinguished _ (mappingCone_triangle_distinguished
    ((NatTrans.mapHomologicalComplex τ _).app (DerivedCategory.Q.objPreimage K))) _
      (τ.derivedCofiberTriangleObjQObjIso _)) _
    (τ.derivedCofiberTriangle.mapIso (DerivedCategory.Q.objObjPreimageIso K).symm)

/-- The cofiber of `τ.mapDerivedCategory` at `K` vanishes exactly when its component at `K` is an
isomorphism. -/
lemma isZero_derivedCofiber_obj_iff (K : DerivedCategory C₁) :
    IsZero (τ.derivedCofiber.obj K) ↔ IsIso (τ.mapDerivedCategory.app K) :=
  Triangle.isZero₃_iff_isIso₁ _ (τ.derivedCofiberTriangle_obj_distinguished K)

/-- The map `G'(K) ⟶ τ.derivedCofiber(K)` is an isomorphism exactly when `F'(K)` vanishes. -/
lemma isIso_derivedCofiberπ_app_iff (K : DerivedCategory C₁) :
    IsIso (τ.derivedCofiberπ.app K) ↔ IsZero (F.mapDerivedCategory.obj K) :=
  (Triangle.isZero₁_iff_isIso₂ _ (τ.derivedCofiberTriangle_obj_distinguished K)).symm

/-- The map `τ.derivedCofiber(K) ⟶ F'(K)[1]` is an isomorphism exactly when `G'(K)` vanishes. -/
lemma isIso_derivedCofiberδ_app_iff (K : DerivedCategory C₁) :
    IsIso (τ.derivedCofiberδ.app K) ↔ IsZero (G.mapDerivedCategory.obj K) :=
  (Triangle.isZero₂_iff_isIso₃ _ (τ.derivedCofiberTriangle_obj_distinguished K)).symm

end CategoryTheory.NatTrans
