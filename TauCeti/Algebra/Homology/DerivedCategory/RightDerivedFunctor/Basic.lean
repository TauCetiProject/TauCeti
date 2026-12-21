/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.Functor.Derived.RightDerived
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-!
# Unbounded right derived functors

Let `F : C ⥤ D` be an additive functor between abelian categories, where every cochain complex
in `C`, with no boundedness assumption, has a K-injective replacement
(`TauCeti.HasKInjectiveResolutions C`, which holds for Grothendieck abelian categories, such as
sheaves of modules). The right derived functor
`F.rightDerivedFunctor : DerivedCategory C ⥤ DerivedCategory D` applies `F` termwise to a
K-injective replacement: it is the composite of the K-injective replacement functor
`TauCeti.kInjectiveReplacement C`, the functor `F.mapHomotopyCategory` induced on homotopy
categories, and the localization functor `DerivedCategory.Qh`
(`CategoryTheory.Functor.rightDerivedFunctorIsoKInjectiveReplacement`).

Together with the transformation `F.rightDerivedFunctorUnith` induced by the replacement maps
`K ⟶ I(K)`, it is a right derived functor of `F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh`
with respect to the quasi-isomorphisms, in the sense of Mathlib's
`CategoryTheory.Functor.IsRightDerivedFunctor`: a left Kan extension along `DerivedCategory.Qh`.
It is an absolute right derived functor: for every functor `G`, `RF ⋙ G` is a right derived
functor of `F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⋙ G`
(`CategoryTheory.Functor.isRightDerivedFunctor_rightDerivedFunctor_comp`). It is triangulated,
and its value on a K-injective complex `I` is `F(I)`
(`CategoryTheory.Functor.rightDerivedFunctorObjIso`), naturally in `I`
(`CategoryTheory.Functor.rightDerivedFunctorObjIso_hom_naturality`). An exact functor is its own
right derived functor: `F.rightDerivedFunctor ≅ F.mapDerivedCategory`
(`CategoryTheory.Functor.rightDerivedFunctorIsoMapDerivedCategory`); in particular the right derived
functor of the identity is the identity (`CategoryTheory.Functor.rightDerivedFunctorIdIso`).
Isomorphic functors have isomorphic right derived functors
(`CategoryTheory.NatIso.rightDerivedFunctor`). The transformation `F.rightDerivedFunctorUnith`
commutes with the shifts, and on single complexes it gives the comparison
`F(X)[n] ⟶ RF(X[n])` (`CategoryTheory.Functor.rightDerivedFunctorSingleUnit`).

Mathlib's `CategoryTheory.Functor.rightDerivedFunctorPlus` is the analogous construction on
bounded below derived categories, using injective resolutions.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Lemma 13.31.7 (Tag 070K)](https://stacks.math.columbia.edu/tag/070K).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits TauCeti Functor

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive]

/-- The right derived functor `RF : D(C) ⥤ D(D)` of an additive functor `F : C ⥤ D`, computed
by applying `F` termwise to K-injective replacements. -/
def rightDerivedFunctor : DerivedCategory C ⥤ DerivedCategory D :=
  kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh

/-- The right derived functor `RF` is the composite of the K-injective replacement functor, the
functor induced by `F` on homotopy categories, and the localization functor `DerivedCategory.Qh`.
-/
def rightDerivedFunctorIsoKInjectiveReplacement :
    F.rightDerivedFunctor ≅ kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  Iso.refl _

/-- The natural transformation `F(K) ⟶ RF(K)` induced by the K-injective replacements
`K ⟶ I(K)`. -/
def rightDerivedFunctorUnith :
    F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⟶ Qh ⋙ F.rightDerivedFunctor :=
  (kInjectiveReplacementAdjunction C).whiskerRightUnit (F.mapHomotopyCategory (.up ℤ) ⋙ Qh)

lemma rightDerivedFunctorUnith_app (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K =
      Qh.map ((F.mapHomotopyCategory _).map ((kInjectiveReplacementAdjunction C).unit.app K)) ≫
        F.rightDerivedFunctorIsoKInjectiveReplacement.inv.app (Qh.obj K) :=
  (Adjunction.whiskerRightUnit_app _ _ _).trans (Category.comp_id _).symm

instance : F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso C (.up ℤ)) :=
  (kInjectiveReplacementAdjunction C).isRightDerivedFunctor_whiskerRightUnit _ _

/-- The right derived functor is an absolute right derived functor: for every functor
`G : D(D) ⥤ H`, the composite `RF ⋙ G` is a right derived functor of
`F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⋙ G` with respect to the quasi-isomorphisms, with the
transformation induced by `F.rightDerivedFunctorUnith`. Natural transformations out of `RF ⋙ G`
are therefore determined by their values on the images of all complexes. -/
instance isRightDerivedFunctor_rightDerivedFunctor_comp {H : Type*} [Category* H]
    (G : DerivedCategory D ⥤ H) :
    (F.rightDerivedFunctor ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom)
      (HomotopyCategory.quasiIso C (.up ℤ)) := by
  have h := (kInjectiveReplacementAdjunction C).isRightDerivedFunctor_whiskerRightUnit
    ((F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙ G) (HomotopyCategory.quasiIso C (.up ℤ))
  have e : whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom =
      (kInjectiveReplacementAdjunction C).whiskerRightUnit _ := by
    ext K
    simp [rightDerivedFunctorUnith, rightDerivedFunctor]
  rw [e]
  exact h

noncomputable instance : F.rightDerivedFunctor.CommShift ℤ :=
  inferInstanceAs ((kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).CommShift ℤ)

instance : F.rightDerivedFunctor.IsTriangulated :=
  inferInstanceAs (kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh).IsTriangulated

/-- The comparison `F(K) ⟶ RF(K)` commutes with the shifts. -/
instance : NatTrans.CommShift F.rightDerivedFunctorUnith ℤ := by
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ Qh
  have e : (kInjectiveReplacementAdjunction C).whiskerRightUnit G = G.leftUnitor.inv ≫
      whiskerRight (kInjectiveReplacementAdjunction C).unit G ≫ (associator _ _ G).hom := by
    ext K
    simp
  -- Expose the whiskered unit while retaining the shift instance on the composite functor
  -- `G`; unfolding the goal also unfolds the derived functor and changes instance inference.
  change NatTrans.CommShift ((kInjectiveReplacementAdjunction C).whiskerRightUnit G) ℤ
  rw [e]
  infer_instance

/-- The comparison `F(X)[n] ⟶ RF(X[n])` for an object `X` placed in degree `n`: the value of
`F.rightDerivedFunctorUnith` on the single complex `X[n]`. -/
def rightDerivedFunctorSingleUnit (n : ℤ) :
    F ⋙ singleFunctor D n ⟶ singleFunctor C n ⋙ F.rightDerivedFunctor :=
  whiskerLeft F (singleFunctorIsoCompQ D n).hom ≫
    whiskerLeft (F ⋙ CochainComplex.singleFunctor D n) (quotientCompQhIso D).inv ≫
    whiskerRight (whiskerRight (F.mapCochainComplexSingleFunctor n).inv
      (HomotopyCategory.quotient D (.up ℤ))) Qh ≫
    whiskerLeft (CochainComplex.singleFunctor C n ⋙ HomotopyCategory.quotient C (.up ℤ))
      F.rightDerivedFunctorUnith ≫
    whiskerRight (whiskerLeft (CochainComplex.singleFunctor C n) (quotientCompQhIso C).hom ≫
      (singleFunctorIsoCompQ C n).inv) F.rightDerivedFunctor

/-- The comparison `F(X)[n] ⟶ RF(X[n])` is induced by the comparison `F(K) ⟶ RF(K)` on the single
complex `K = X[n]`, through `F(X[n]) ≅ F(X)[n]`. -/
lemma rightDerivedFunctorSingleUnit_app (n : ℤ) (X : C) :
    (F.rightDerivedFunctorSingleUnit n).app X =
      (singleFunctorIsoCompQ D n).hom.app (F.obj X) ≫ (quotientCompQhIso D).inv.app _ ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((F.mapCochainComplexSingleFunctor n).inv.app X)) ≫
        F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((CochainComplex.singleFunctor C n).obj X)) ≫
        F.rightDerivedFunctor.map ((quotientCompQhIso C).hom.app _ ≫
          (singleFunctorIsoCompQ C n).inv.app X) := by
  dsimp only [rightDerivedFunctorSingleUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  simp only [Functor.comp_obj, Functor.map_comp]

/-- The comparison from degreewise application of an additive functor to its
right derived functor. -/
def rightDerivedFunctorUnit :
    F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ F.rightDerivedFunctor :=
  let e := Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
    (quotientCompQhIso D).symm
  let e' := Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).symm Qh
  let e'' := Functor.isoWhiskerRight (quotientCompQhIso C)
    F.rightDerivedFunctor
  e.hom ≫ (Functor.associator _ _ _).inv ≫ e'.hom ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ F.rightDerivedFunctorUnith ≫ (Functor.associator _ _ _).inv ≫ e''.hom

instance : NatTrans.CommShift F.rightDerivedFunctorUnit ℤ := by
  simp only [rightDerivedFunctorUnit, isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

/-- The comparison on cochain complexes is induced by the comparison on the homotopy category. -/
lemma rightDerivedFunctorUnit_app (I : CochainComplex C ℤ) :
    F.rightDerivedFunctorUnit.app I =
      (quotientCompQhIso D).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj I) ≫
        Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app I) ≫
        F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C (.up ℤ)).obj I) ≫
        F.rightDerivedFunctor.map ((quotientCompQhIso C).hom.app I) := by
  simp only [rightDerivedFunctorUnit, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    Iso.symm_hom, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    associator_hom_app, Category.id_comp]

omit [HasDerivedCategory C] [HasKInjectiveResolutions C] in
private lemma isLeftKanExtension_cochainQuotient {H : Type*} [Category* H]
    (T : HomotopyCategory C (.up ℤ) ⥤ H) :
    T.IsLeftKanExtension (𝟙 ((HomotopyCategory.quotient C (.up ℤ)) ⋙ T)) := by
  let p := HomotopyCategory.quotient C (.up ℤ)
  let W := (whiskeringLeft _ _ H).obj p
  let : W.Full := inferInstanceAs
    (((whiskeringLeft _ _ H).obj (CategoryTheory.Quotient.functor (homotopic C (.up ℤ)))).Full)
  have : W.Faithful := inferInstanceAs
    (((whiskeringLeft _ _ H).obj (CategoryTheory.Quotient.functor (homotopic C (.up ℤ)))).Faithful)
  let (b : p.LeftExtension (p ⋙ T)) : Unique (LeftExtension.mk T (𝟙 (p ⋙ T)) ⟶ b) := by
    refine ⟨⟨StructuredArrow.homMk (W.preimage b.hom) (by
      -- Express the extension equation using the full precomposition functor.
      change 𝟙 _ ≫ W.map (W.preimage b.hom) = b.hom
      simp)⟩, fun f ↦ ?_⟩
    ext1
    apply W.map_injective
    have hf := f.w
    -- Express the two extension maps in the target of faithful precomposition.
    change 𝟙 _ ≫ W.map f.right = b.hom at hf
    change W.map f.right = W.map (W.preimage b.hom)
    simpa only [W.map_preimage, Category.id_comp] using hf
  exact ⟨⟨IsInitial.ofUnique _⟩⟩

/-- The comparison on cochain complexes is universal even after postcomposition. -/
instance isRightDerivedFunctor_rightDerivedFunctorUnit_comp {H : Type*} [Category* H]
    (G : DerivedCategory D ⥤ H) :
    (F.rightDerivedFunctor ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorUnit G ≫ (associator _ _ _).hom)
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  rw [isRightDerivedFunctor_iff_isLeftKanExtension]
  let p := HomotopyCategory.quotient C (.up ℤ)
  let T := (F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙ G
  let B := F.rightDerivedFunctor ⋙ G
  let β : T ⟶ (Qh (C := C)) ⋙ B :=
    whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom
  let E : (F.mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙ G ≅ p ⋙ T :=
    isoWhiskerRight
      (isoWhiskerLeft _ (quotientCompQhIso D).symm ≪≫ (associator _ _ _).symm ≪≫
        isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).symm Qh ≪≫
        associator _ _ _) G ≪≫ associator _ _ _
  have := isLeftKanExtension_cochainQuotient (C := C) T
  have : B.IsLeftKanExtension β :=
    (isRightDerivedFunctor_iff_isLeftKanExtension B β (HomotopyCategory.quasiIso C (.up ℤ))).mp
      (F.isRightDerivedFunctor_rightDerivedFunctor_comp G)
  let γ := whiskerLeft p β ≫ (associator _ _ _).inv ≫ whiskerRight (quotientCompQhIso C).hom B
  have : B.IsLeftKanExtension γ :=
    (isLeftKanExtension_iff_postcompose (𝟙 (p ⋙ T)) Q (quotientCompQhIso C) β γ
      (Category.id_comp _)).mp inferInstance
  have h : E.hom ≫ γ = whiskerRight F.rightDerivedFunctorUnit G ≫ (associator _ _ _).hom := by
    ext I
    simp [E, γ, β, B, p, rightDerivedFunctorUnit_app, Category.assoc, Functor.comp_map]
  exact (isLeftKanExtension_iff_of_iso₂ γ _ E.symm (Iso.refl _) (by
    rw [← h]
    ext I
    simp)).mp inferInstance

instance : F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnit
    (HomologicalComplex.quasiIso C (.up ℤ)) := by
  rw [isRightDerivedFunctor_iff_isLeftKanExtension]
  refine (isLeftKanExtension_iff_of_iso (F.rightDerivedFunctor.rightUnitor)
    (whiskerRight F.rightDerivedFunctorUnit (𝟭 _) ≫ (associator _ _ _).hom) _ ?_).mp ?_
  · ext I
    simp
  · exact (isRightDerivedFunctor_iff_isLeftKanExtension _ _ (HomologicalComplex.quasiIso C
      (.up ℤ))).mp (F.isRightDerivedFunctor_rightDerivedFunctorUnit_comp (𝟭 _))

/-- The comparison on a single object factors through the comparison on its single complex. -/
lemma rightDerivedFunctorSingleUnit_app_eq (n : ℤ) (X : C) :
    (F.rightDerivedFunctorSingleUnit n).app X =
      (singleFunctorIsoCompQ D n).hom.app (F.obj X) ≫
        Q.map ((F.mapCochainComplexSingleFunctor n).inv.app X) ≫
        F.rightDerivedFunctorUnit.app ((CochainComplex.singleFunctor C n).obj X) ≫
        F.rightDerivedFunctor.map ((singleFunctorIsoCompQ C n).inv.app X) := by
  rw [rightDerivedFunctorSingleUnit_app, rightDerivedFunctorUnit_app]
  have h := (quotientCompQhIso D).inv.naturality
    ((F.mapCochainComplexSingleFunctor n).inv.app X)
  simp only [Functor.comp_map, Functor.map_comp, Functor.mapHomotopyCategoryFactors_inv_app,
    (Qh (C := D)).map_id, Category.assoc] at h ⊢
  rw [reassoc_of% h]
  -- The two presentations of the localized homotopy complex are definitionally equal.
  refine congrArg ((singleFunctorIsoCompQ D n).hom.app (F.obj X) ≫
    (quotientCompQhIso D).inv.app _ ≫
    Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
      ((F.mapCochainComplexSingleFunctor n).inv.app X)) ≫ ·) (Category.id_comp _).symm

/-- On a K-injective complex, the comparison `F(K) ⟶ RF(K)` is an isomorphism. -/
instance (K : HomotopyCategory C (.up ℤ)) [CochainComplex.IsKInjective K.as] :
    IsIso (F.rightDerivedFunctorUnith.app K) := by
  rw [rightDerivedFunctorUnith_app]
  infer_instance

instance (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (F.rightDerivedFunctorUnit.app I) := by
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient C (.up ℤ)).obj I).as := ‹_›
  rw [rightDerivedFunctorUnit_app]
  infer_instance

/-- The right derived functor sends a K-injective complex `I` to `F(I)`. -/
def rightDerivedFunctorObjIso (I : CochainComplex C ℤ) [I.IsKInjective] :
    F.rightDerivedFunctor.obj (Q.obj I) ≅ Q.obj ((F.mapHomologicalComplex _).obj I) :=
  (asIso (F.rightDerivedFunctorUnit.app I)).symm

/-- The forward comparison on a K-injective complex is the inverse of the degreewise comparison. -/
@[simp]
lemma rightDerivedFunctorObjIso_hom (I : CochainComplex C ℤ) [I.IsKInjective] :
    (F.rightDerivedFunctorObjIso I).hom = CategoryTheory.inv (F.rightDerivedFunctorUnit.app I) :=
  (rfl)

/-- The inverse comparison isomorphism on a K-injective complex is the degreewise comparison. -/
@[simp]
lemma rightDerivedFunctorObjIso_inv (I : CochainComplex C ℤ) [I.IsKInjective] :
    (F.rightDerivedFunctorObjIso I).inv = F.rightDerivedFunctorUnit.app I := (rfl)

/-- The isomorphisms `RF(I) ≅ F(I)` on K-injective complexes are natural: for a morphism
`φ : I ⟶ J` of K-injective complexes, `RF` acts on `Q.map φ` as `F` acts termwise on `φ`. -/
@[reassoc]
lemma rightDerivedFunctorObjIso_hom_naturality {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (φ : I ⟶ J) :
    F.rightDerivedFunctor.map (Q.map φ) ≫ (F.rightDerivedFunctorObjIso J).hom =
      (F.rightDerivedFunctorObjIso I).hom ≫ Q.map ((F.mapHomologicalComplex _).map φ) := by
  simpa only [rightDerivedFunctorObjIso_hom, Functor.comp_map] using
    (F.rightDerivedFunctorUnit.naturality_inv φ).symm

/-- An exact functor is its own right derived functor: `RF` is the functor `F.mapDerivedCategory`
induced by `F` on derived categories. -/
def rightDerivedFunctorIsoMapDerivedCategory [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    F.rightDerivedFunctor ≅ F.mapDerivedCategory :=
  isoWhiskerLeft (kInjectiveReplacement C) F.mapDerivedCategoryFactorsh.symm ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (asIso (kInjectiveReplacementAdjunction C).counit) F.mapDerivedCategory ≪≫
    F.mapDerivedCategory.leftUnitor

/-- For an exact functor, the map into its right derived image agrees with the inverse
localization comparison under `rightDerivedFunctorIsoMapDerivedCategory`. -/
@[reassoc]
lemma comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K ≫
        F.rightDerivedFunctorIsoMapDerivedCategory.hom.app (Qh.obj K) =
      F.mapDerivedCategoryFactorsh.inv.app K := by
  simp only [rightDerivedFunctorUnith_app, rightDerivedFunctorIsoMapDerivedCategory,
    Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    leftUnitor_hom_app, asIso_hom, rightDerivedFunctorIsoKInjectiveReplacement,
    Iso.refl_inv, NatTrans.id_app, rightDerivedFunctor, Functor.comp_obj,
    Category.comp_id]
  have h := F.mapDerivedCategoryFactorsh.inv.naturality
    ((kInjectiveReplacementAdjunction C).unit.app K)
  dsimp only [Functor.comp_map] at h
  rw [reassoc_of% h]
  simp only [Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

/-- The degreewise comparison for an exact functor is an isomorphism on every complex. -/
instance [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex C ℤ) :
    IsIso (F.rightDerivedFunctorUnit.app K) := by
  let I := (HomotopyCategory.quotient C (.up ℤ)).obj K
  let e := F.rightDerivedFunctorIsoMapDerivedCategory.hom.app (Qh.obj I)
  have h : IsIso (F.rightDerivedFunctorUnith.app I ≫ e) := by
    dsimp only [e]
    rw [F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app]
    infer_instance
  have : IsIso (F.rightDerivedFunctorUnith.app I) :=
    IsIso.of_isIso_comp_right _ e
  rw [F.rightDerivedFunctorUnit_app]
  infer_instance

variable (C) in
/-- The right derived functor of the identity functor is the identity functor. -/
def rightDerivedFunctorIdIso : (𝟭 C).rightDerivedFunctor ≅ 𝟭 (DerivedCategory C) :=
  (𝟭 C).rightDerivedFunctorIsoMapDerivedCategory ≪≫ mapDerivedCategoryIdIso C

end CategoryTheory.Functor

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Isomorphic additive functors have isomorphic right derived functors. -/
def rightDerivedFunctor (e : F ≅ G) : F.rightDerivedFunctor ≅ G.rightDerivedFunctor :=
  isoWhiskerLeft (kInjectiveReplacement C)
    (isoWhiskerRight (NatIso.mapHomotopyCategory e (.up ℤ)) Qh)

/-- The comparison of right derived functors induced by an isomorphism is compatible with the
maps from complexes into their right derived images. -/
@[reassoc]
lemma comp_rightDerivedFunctor_hom_app (e : F ≅ G) (K : HomotopyCategory C (.up ℤ)) :
    F.rightDerivedFunctorUnith.app K ≫ (rightDerivedFunctor e).hom.app (Qh.obj K) =
      Qh.map ((NatIso.mapHomotopyCategory e (.up ℤ)).hom.app K) ≫
        G.rightDerivedFunctorUnith.app K := by
  simp only [Functor.rightDerivedFunctorUnith_app, rightDerivedFunctor,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.rightDerivedFunctorIsoKInjectiveReplacement, Iso.refl_inv, NatTrans.id_app,
    Functor.rightDerivedFunctor, Functor.comp_obj, Category.comp_id, ← Functor.map_comp]
  exact Qh.congr_map ((NatIso.mapHomotopyCategory e (.up ℤ)).hom.naturality _)

end CategoryTheory.NatIso
