/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone

/-!
# The derived mapping cone of a natural transformation of exact functors

Let `τ : F ⟶ G` be a natural transformation of exact functors `C₁ ⥤ C₂` between abelian
categories. A cone of the induced transformation `F' ⟶ G'` of derived functors is not functorial
in the triangulated category `D(C₂)`, but the mapping cones of `F(K) ⟶ G(K)` are functorial in the
complex `K` and preserve quasi-isomorphisms. They induce the functor
`CategoryTheory.NatTrans.derivedMappingCone τ : D(C₁) ⥤ D(C₂)`, computed on the class of a complex
by `CategoryTheory.NatTrans.derivedMappingConeFactors`.

With the inclusion `CategoryTheory.NatTrans.derivedMappingConeInr τ` and the connecting morphism
`CategoryTheory.NatTrans.derivedMappingConeδ τ` it forms a functorial triangle
`F' ⟶ G' ⟶ cone τ ⟶ F'⟦1⟧` (`CategoryTheory.NatTrans.derivedMappingConeTriangle τ`), which is
distinguished (`CategoryTheory.NatTrans.derivedMappingConeTriangle_obj_distinguished`) and is the
mapping cone triangle of `F(K) ⟶ G(K)` on the class of a complex `K`
(`CategoryTheory.NatTrans.derivedMappingConeTriangleObjQIso`). Hence the derived mapping cone
vanishes at an object exactly when `F' ⟶ G'` is an isomorphism there
(`CategoryTheory.NatTrans.isZero_derivedMappingCone_obj_iff`).

Precomposing the derived mapping cone of `τ` with the derived functor of an exact functor `H`
gives the derived mapping cone of the whiskering of `τ` by `H`, or of any transformation isomorphic
to it (`CategoryTheory.NatTrans.derivedMappingConeCompIso`), compatibly with the inclusions and
the connecting morphisms.
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated CochainComplex

universe w₀ w₁ w₂

namespace CategoryTheory.NatTrans

section Complexes

variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂] {H : C₀ ⥤ C₁} {F G : C₁ ⥤ C₂}
  {F' G' : C₀ ⥤ C₂} [H.Additive] [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  {τ : F ⟶ G} {τ' : F' ⟶ G'} (e₁ : H ⋙ F ≅ F') (e₂ : H ⋙ G ≅ G')

/-- A commutative square of natural transformations between a whiskering of `τ` and `τ'` induces
a commutative square on complexes. -/
private lemma mapHomologicalComplexCompIso_comm
    (comm : Functor.whiskerLeft H τ ≫ e₂.hom = e₁.hom ≫ τ') (K : CochainComplex C₀ ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((H.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).hom.app K =
      (Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).hom.app K ≫
        (τ'.mapHomologicalComplex (.up ℤ)).app K := by
  ext n
  simpa using congr_app comm (K.X n)

/-- The isomorphism of functors on complexes underlying `derivedMappingConeCompIso`. -/
private noncomputable def mapHomologicalComplexCompMappingConeFunctorIso
    [Limits.HasBinaryBiproducts C₂]
    (comm : Functor.whiskerLeft H τ ≫ e₂.hom = e₁.hom ≫ τ') :
    H.mapHomologicalComplex (.up ℤ) ⋙ mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ≅
      mappingConeFunctor (τ'.mapHomologicalComplex (.up ℤ)) :=
  NatIso.ofComponents
    (fun K ↦ mappingCone.mapIso ((Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).app K)
      ((Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).app K)
      (mapHomologicalComplexCompIso_comm e₁ e₂ comm K))
    fun {K L} f ↦ by
      refine (mappingCone.map_comp _ _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality _).symm
        _ _ (mapHomologicalComplexCompIso_comm e₁ e₂ comm L)).symm.trans (Eq.trans ?_
          (mappingCone.map_comp _ _ _ _ _ (mapHomologicalComplexCompIso_comm e₁ e₂ comm K)
            _ _ ((τ'.mapHomologicalComplex (.up ℤ)).naturality f).symm))
      congr 1
      · exact (Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).hom.naturality f
      · exact (Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).hom.naturality f

end Complexes

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] {C₂ : Type*} [Category* C₂] [Abelian C₂]
  {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)

/-- The mapping cones of a natural transformation of exact functors, applied termwise to
complexes, preserve quasi-isomorphisms. -/
lemma quasiIso_isInvertedBy_mappingConeFunctor_comp_Q [HasDerivedCategory.{w₂} C₂] :
    (HomologicalComplex.quasiIso C₁ (.up ℤ)).IsInvertedBy
      (mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q) := by
  intro K L f (hf : QuasiIso f)
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  have : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  exact (isIso_Q_map_iff_quasiIso _ _).2
    (mappingCone.quasiIso_map _ _ _ _ ((τ.mapHomologicalComplex (.up ℤ)).naturality f).symm)

variable [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂]

/-- The **derived mapping cone** of a natural transformation `τ : F ⟶ G` of exact functors: the
functor on derived categories induced by the mapping cones of `F(K) ⟶ G(K)`, for complexes `K`. -/
noncomputable def derivedMappingCone : DerivedCategory C₁ ⥤ DerivedCategory C₂ :=
  Localization.lift _ τ.quasiIso_isInvertedBy_mappingConeFunctor_comp_Q Q

/-- The derived mapping cone is induced by the mapping cones of complexes. -/
@[no_expose]
noncomputable instance : Localization.Lifting Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q) τ.derivedMappingCone :=
  Localization.liftingLift _ τ.quasiIso_isInvertedBy_mappingConeFunctor_comp_Q _

/-- On the class of a complex `K`, the derived mapping cone of `τ : F ⟶ G` is the mapping cone of
`F(K) ⟶ G(K)`. -/
noncomputable def derivedMappingConeFactors :
    Q ⋙ τ.derivedMappingCone ≅ mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q :=
  Localization.Lifting.iso Q (HomologicalComplex.quasiIso _ _) _ _

/-- The comparison isomorphism `derivedMappingConeFactors` is natural in the complex. -/
@[reassoc]
lemma derivedMappingConeFactors_hom_naturality {K L : CochainComplex C₁ ℤ} (f : K ⟶ L) :
    τ.derivedMappingCone.map (Q.map f) ≫ τ.derivedMappingConeFactors.hom.app L =
      τ.derivedMappingConeFactors.hom.app K ≫
        Q.map ((mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ))).map f) :=
  τ.derivedMappingConeFactors.hom.naturality f

/-- The morphism from the target of `τ : F ⟶ G` to its derived mapping cone, induced by the
inclusions of the complexes `G(K)` into the mapping cones. -/
noncomputable def derivedMappingConeInr : G.mapDerivedCategory ⟶ τ.derivedMappingCone :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (G.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q) _ _
    (Functor.whiskerRight (mappingConeInrShortComplex (τ.mapHomologicalComplex (.up ℤ))).f Q)

/-- The connecting morphism from the derived mapping cone of `τ : F ⟶ G` to the shift of its
source, induced by the third morphisms of the mapping cone triangles. -/
noncomputable def derivedMappingConeδ :
    τ.derivedMappingCone ⟶ F.mapDerivedCategory ⋙ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q)
    ((F.mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙ shiftFunctor _ (1 : ℤ)) _ _
    (Functor.whiskerRight (mappingConeInrShortComplex (τ.mapHomologicalComplex (.up ℤ))).g Q ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ)) (Q.commShiftIso (1 : ℤ)).hom ≫
      (Functor.associator _ _ _).inv)

/-- On the class of a complex `K`, the morphism `derivedMappingConeInr` is the inclusion of `G(K)`
into the mapping cone of `F(K) ⟶ G(K)`. -/
@[reassoc]
lemma derivedMappingConeInr_app_Q_obj (K : CochainComplex C₁ ℤ) :
    τ.derivedMappingConeInr.app (Q.obj K) =
      G.mapDerivedCategoryFactors.hom.app K ≫
        Q.map (mappingCone.inr ((τ.mapHomologicalComplex (.up ℤ)).app K)) ≫
          τ.derivedMappingConeFactors.inv.app K :=
  Localization.liftNatTrans_app ..

/-- On the class of a complex `K`, the connecting morphism `derivedMappingConeδ` is the third
morphism of the mapping cone triangle of `F(K) ⟶ G(K)`. -/
@[reassoc]
lemma derivedMappingConeδ_app_Q_obj (K : CochainComplex C₁ ℤ) :
    τ.derivedMappingConeδ.app (Q.obj K) =
      τ.derivedMappingConeFactors.hom.app K ≫
        Q.map (mappingCone.triangle ((τ.mapHomologicalComplex (.up ℤ)).app K)).mor₃ ≫
          (Q.commShiftIso (1 : ℤ)).hom.app _ ≫
            (F.mapDerivedCategoryFactors.inv.app K)⟦(1 : ℤ)⟧' := by
  rw [derivedMappingConeδ, Localization.liftNatTrans_app]
  -- The components of the associators are identities, by definition.
  change _ ≫ (Q.map _ ≫ 𝟙 _ ≫ (Q.commShiftIso (1 : ℤ)).hom.app _ ≫ 𝟙 _) ≫ _ = _
  rw [Category.id_comp, Category.comp_id, Category.assoc]
  rfl

/-- The triangle `F' ⟶ G' ⟶ cone τ ⟶ F'⟦1⟧` of functors on derived categories attached to a
natural transformation `τ : F ⟶ G` of exact functors. It is distinguished
(`CategoryTheory.NatTrans.derivedMappingConeTriangle_obj_distinguished`). -/
@[expose, simps! obj map_hom₁ map_hom₂ map_hom₃]
noncomputable def derivedMappingConeTriangle :
    DerivedCategory C₁ ⥤ Triangle (DerivedCategory C₂) :=
  Triangle.functorMk τ.mapDerivedCategory τ.derivedMappingConeInr τ.derivedMappingConeδ

/-- On the class of a complex `K`, the triangle `F' ⟶ G' ⟶ cone τ ⟶ F'⟦1⟧` is the image of the
mapping cone triangle of `F(K) ⟶ G(K)`. -/
@[expose, simps! hom_hom₁ hom_hom₂ hom_hom₃]
noncomputable def derivedMappingConeTriangleObjQIso (K : CochainComplex C₁ ℤ) :
    τ.derivedMappingConeTriangle.obj (Q.obj K) ≅
      Q.mapTriangle.obj (mappingCone.triangle ((τ.mapHomologicalComplex (.up ℤ)).app K)) :=
  Triangle.isoMk _ _ (F.mapDerivedCategoryFactors.app K) (G.mapDerivedCategoryFactors.app K)
    (τ.derivedMappingConeFactors.app K)
    (by simp [derivedMappingConeTriangle, mapDerivedCategory_app_Q_obj])
    ((Iso.eq_comp_inv (τ.derivedMappingConeFactors.app K)).1
      ((τ.derivedMappingConeInr_app_Q_obj K).trans (Category.assoc _ _ _).symm))
    ((Iso.eq_comp_inv ((shiftFunctor _ (1 : ℤ)).mapIso (F.mapDerivedCategoryFactors.app K))).1
      ((τ.derivedMappingConeδ_app_Q_obj K).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))

/-- The triangle `F' ⟶ G' ⟶ cone τ ⟶ F'⟦1⟧` is distinguished at every object. -/
theorem derivedMappingConeTriangle_obj_distinguished (K : DerivedCategory C₁) :
    τ.derivedMappingConeTriangle.obj K ∈ distTriang _ :=
  isomorphic_distinguished _ (mappingCone_triangle_distinguished _) _
    (τ.derivedMappingConeTriangle.mapIso (Q.objObjPreimageIso K).symm ≪≫
      τ.derivedMappingConeTriangleObjQIso _)

/-- The derived mapping cone of `τ : F ⟶ G` vanishes at an object exactly when the induced
transformation `F' ⟶ G'` of derived functors is an isomorphism there. -/
lemma isZero_derivedMappingCone_obj_iff (K : DerivedCategory C₁) :
    IsZero (τ.derivedMappingCone.obj K) ↔ IsIso (τ.mapDerivedCategory.app K) :=
  Triangle.isZero₃_iff_isIso₁ _ (τ.derivedMappingConeTriangle_obj_distinguished K)

/-- The derived mapping cone of `τ : F ⟶ G` vanishes at an object `X` placed in degree `n` exactly
when `τ` is an isomorphism at `X`. -/
lemma isZero_derivedMappingCone_obj_singleFunctor_obj_iff (X : C₁) (n : ℤ) :
    IsZero (τ.derivedMappingCone.obj ((DerivedCategory.singleFunctor C₁ n).obj X)) ↔
      IsIso (τ.app X) := by
  rw [isZero_derivedMappingCone_obj_iff, mapDerivedCategory_app_singleFunctor_obj,
    isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun _ ↦ isIso_of_fully_faithful (DerivedCategory.singleFunctor C₂ n) _,
    fun _ ↦ inferInstance⟩

section Comp

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasDerivedCategory.{w₀} C₀]
  (H : C₀ ⥤ C₁) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {F' G' : C₀ ⥤ C₂} [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {τ' : F' ⟶ G'} (e₁ : H ⋙ F ≅ F') (e₂ : H ⋙ G ≅ G')
  (comm : Functor.whiskerLeft H τ ≫ e₂.hom = e₁.hom ≫ τ')

/-- The derived mapping cone of `τ`, precomposed with the derived functor of `H`, is induced by
the mapping cones of `F(H(K)) ⟶ G(H(K))`. -/
@[no_expose]
noncomputable instance : Localization.Lifting Q (HomologicalComplex.quasiIso C₀ (.up ℤ))
    (H.mapHomologicalComplex (.up ℤ) ⋙
      mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q)
    (H.mapDerivedCategory ⋙ τ.derivedMappingCone) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight H.mapDerivedCategoryFactors _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ τ.derivedMappingConeFactors⟩

/-- Precomposing the derived mapping cone of `τ : F ⟶ G` with the derived functor of an exact
functor `H` gives the derived mapping cone of any `τ' : F' ⟶ G'` identified by
`e₁ : H ⋙ F ≅ F'` and `e₂ : H ⋙ G ≅ G'` with the whiskering of `τ` by `H`. -/
noncomputable def derivedMappingConeCompIso :
    H.mapDerivedCategory ⋙ τ.derivedMappingCone ≅ τ'.derivedMappingCone :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C₀ (.up ℤ))
    (H.mapHomologicalComplex (.up ℤ) ⋙
      mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ⋙ Q)
    (mappingConeFunctor (τ'.mapHomologicalComplex (.up ℤ)) ⋙ Q) _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (mapHomologicalComplexCompMappingConeFunctorIso e₁ e₂ comm) Q)

/-- On the class of a complex `K`, the isomorphism `derivedMappingConeCompIso` is the map of
mapping cones induced by `F(H(K)) ≅ F'(K)` and `G(H(K)) ≅ G'(K)`. -/
lemma derivedMappingConeCompIso_hom_app_Q_obj (K : CochainComplex C₀ ℤ) :
    (τ.derivedMappingConeCompIso H e₁ e₂ comm).hom.app (Q.obj K) =
      τ.derivedMappingCone.map (H.mapDerivedCategoryFactors.hom.app K) ≫
        τ.derivedMappingConeFactors.hom.app ((H.mapHomologicalComplex (.up ℤ)).obj K) ≫
          Q.map (mappingCone.map _ _
            ((Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).hom.app K)
            ((Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).hom.app K)
            (by ext n; simpa using congr_app comm (K.X n))) ≫
            τ'.derivedMappingConeFactors.inv.app K := by
  rw [derivedMappingConeCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  -- The components of the associators are identities, by definition.
  change (𝟙 _ ≫ τ.derivedMappingCone.map _ ≫ 𝟙 _ ≫ τ.derivedMappingConeFactors.hom.app _) ≫
    (𝟙 _ ≫ Q.map _) ≫ _ = _
  simp only [Category.id_comp, Category.assoc]
  rfl

/-- The isomorphism `derivedMappingConeCompIso` is compatible with the morphisms
`derivedMappingConeInr`. -/
@[reassoc]
lemma derivedMappingConeInr_app_comp_derivedMappingConeCompIso_hom_app (X : DerivedCategory C₀) :
    τ.derivedMappingConeInr.app (H.mapDerivedCategory.obj X) ≫
        (τ.derivedMappingConeCompIso H e₁ e₂ comm).hom.app X =
      (Functor.mapDerivedCategoryCompIso H G ≪≫ NatIso.mapDerivedCategory e₂).hom.app X ≫
        τ'.derivedMappingConeInr.app X := by
  suffices h : Functor.whiskerLeft H.mapDerivedCategory τ.derivedMappingConeInr ≫
      (τ.derivedMappingConeCompIso H e₁ e₂ comm).hom =
      (Functor.mapDerivedCategoryCompIso H G ≪≫ NatIso.mapDerivedCategory e₂).hom ≫
        τ'.derivedMappingConeInr from congr_app h X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₀ (.up ℤ)) fun K ↦ ?_
  have h : mappingCone.inr _ ≫ mappingCone.map _ _ _ _
      (mapHomologicalComplexCompIso_comm e₁ e₂ comm K) =
        (mapHomologicalComplex e₂.hom (.up ℤ)).app K ≫ mappingCone.inr _ :=
    (mappingCone.triangleMap _ _ _ _ (mapHomologicalComplexCompIso_comm e₁ e₂ comm K)).comm₂
  have h' := (Q.map_comp _ _).symm.trans ((congrArg Q.map h).trans (Q.map_comp _ _))
  simp only [comp_app, Functor.whiskerLeft_app, Iso.trans_hom, NatIso.mapDerivedCategory_hom,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [derivedMappingConeCompIso_hom_app_Q_obj, ← naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [derivedMappingConeInr_app_Q_obj, derivedMappingConeInr_app_Q_obj]
  simp only [Category.assoc]
  congr 2
  -- `mappingConeFunctor` and `mappingCone` agree on objects by definition only, hence `erw`.
  erw [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% h', Iso.inv_hom_id_app_assoc]

/-- The isomorphism `derivedMappingConeCompIso` is compatible with the connecting morphisms
`derivedMappingConeδ`. -/
@[reassoc]
lemma derivedMappingConeCompIso_hom_app_comp_derivedMappingConeδ_app (X : DerivedCategory C₀) :
    (τ.derivedMappingConeCompIso H e₁ e₂ comm).hom.app X ≫ τ'.derivedMappingConeδ.app X =
      τ.derivedMappingConeδ.app (H.mapDerivedCategory.obj X) ≫
        ((Functor.mapDerivedCategoryCompIso H F ≪≫
          NatIso.mapDerivedCategory e₁).hom.app X)⟦(1 : ℤ)⟧' := by
  suffices h : (τ.derivedMappingConeCompIso H e₁ e₂ comm).hom ≫ τ'.derivedMappingConeδ =
      Functor.whiskerLeft H.mapDerivedCategory τ.derivedMappingConeδ ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
          (Functor.mapDerivedCategoryCompIso H F ≪≫ NatIso.mapDerivedCategory e₁).hom
            (shiftFunctor _ (1 : ℤ)) from
    (congr_app h X).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₀ (.up ℤ)) fun K ↦ ?_
  have h : mappingCone.map _ _ _ _ (mapHomologicalComplexCompIso_comm e₁ e₂ comm K) ≫
      (mappingCone.triangle _).mor₃ = (mappingCone.triangle _).mor₃ ≫
        ((mapHomologicalComplex e₁.hom (.up ℤ)).app K)⟦(1 : ℤ)⟧' :=
    (mappingCone.triangleMap _ _ _ _
      (mapHomologicalComplexCompIso_comm e₁ e₂ comm K)).comm₃.symm
  have h' := (Q.map_comp _ _).symm.trans ((congrArg Q.map h).trans (Q.map_comp _ _))
  simp only [comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, Iso.trans_hom, NatIso.mapDerivedCategory_hom,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [derivedMappingConeCompIso_hom_app_Q_obj, derivedMappingConeδ_app_Q_obj]
  simp only [Category.assoc, Functor.map_comp]
  have hδ := τ.derivedMappingConeδ.naturality (H.mapDerivedCategoryFactors.hom.app K)
  have hs := (Q.commShiftIso (1 : ℤ)).hom.naturality ((mapHomologicalComplex e₁.hom (.up ℤ)).app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hδ hs
  rw [← reassoc_of% hδ, derivedMappingConeδ_app_Q_obj]
  simp only [Category.assoc]
  congr 2
  -- As above, `erw` sees through the objects of `mappingConeFunctor`.
  erw [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% h', reassoc_of% hs,
    ← Functor.map_comp_assoc _ (F.mapDerivedCategoryFactors.inv.app _), Iso.inv_hom_id_app,
    Functor.map_id, Category.id_comp]
  rfl

end Comp

end CategoryTheory.NatTrans
