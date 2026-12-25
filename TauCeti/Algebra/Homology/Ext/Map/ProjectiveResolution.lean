/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Exact functors and classes of cocycles of projective resolutions

Let `F : C ⥤ D` be an exact functor between abelian categories, `R` a projective resolution of
`X : C` and `R'` a projective resolution of `F(X)`. The complex `F(R)` is a resolution of `F(X)`,
in general not by projective objects, and there is a chain map `α : R' ⟶ F(R)` over the identity of
`F(X)`. Mathlib's `CategoryTheory.ProjectiveResolution.extMk` attaches a class in `Extⁿ(X, Y)` to a
cocycle `f : Rₙ ⟶ Y`. This file shows that `F` sends the class of `f` to the class of the cocycle
`R'ₙ ⟶ F(Rₙ) ⟶ F(Y)`, the composite of `α` and `F(f)`
(`CategoryTheory.ProjectiveResolution.mapExactFunctor_extMk`).

For the restriction of representations along a group homomorphism, this computes the restriction
of `Ext` groups on cocycles. The analogous statement for resolutions of the second variable is
`CochainComplex.mapExactFunctor_extMk`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press (1994), §2.2 and §10.7.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomComplex

universe w w' v v' u u'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {X Y : C} (R : ProjectiveResolution X)

section Cochain

variable (F : C ⥤ D) [F.Additive] (R' : ProjectiveResolution (F.obj X))
  (α : R'.complex ⟶ (F.mapHomologicalComplex _).obj R.complex)

/-- The chain map `α : R' ⟶ F(R)`, extended by zero to complexes indexed by `ℤ`. -/
private noncomputable def mapComparison :
    R'.cochainComplex ⟶ (F.mapHomologicalComplex _).obj R.cochainComplex :=
  HomologicalComplex.extendMap α _ ≫ (HomologicalComplex.mapExtendIso F R.complex _).inv

private lemma mapComparison_f (n : ℕ) (i : ℤ) (h : -n = i) : (mapComparison R F R' α).f i =
    (R'.cochainComplexXIso i n h).hom ≫ α.f n ≫ F.map (R.cochainComplexXIso i n h).inv := by
  refine (HomologicalComplex.comp_f _ _ _).trans ?_
  rw [HomologicalComplex.extendMap_f _ _ (i := n) (by simpa using h),
    HomologicalComplex.mapExtendIso_inv_f _ _ _ (j := n) (by simpa using h)]
  -- `cochainComplexXIso` is by definition the isomorphism `extendXIso`.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (α.f n ≫ ·) (Iso.inv_hom_id_assoc _ _))))

/-- The degree-zero component of the comparison between `F` of a single complex and the single
complex of the image. -/
private lemma mapCochainComplexSingleFunctor_hom_app_f_zero (Z : C) :
    ((F.mapCochainComplexSingleFunctor 0).hom.app Z).f 0 =
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj Z)).inv :=
  HomologicalComplex.singleMapHomologicalComplex_hom_app_self F (.up ℤ) 0 Z

/-- If `α` lies over the identity of `F(X)`, then so does its extension. -/
private lemma mapComparison_comp_π' (hα : α.f 0 ≫ F.map (R.π.f 0) = R'.π.f 0) :
    mapComparison R F R' α ≫ (F.mapHomologicalComplex _).map R.π' ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app X = R'.π' := by
  refine HomologicalComplex.to_single_hom_ext ?_
  refine (HomologicalComplex.comp_f _ _ _).trans
    ((congrArg (_ ≫ ·) (HomologicalComplex.comp_f _ _ _)).trans ?_)
  rw [mapComparison_f R F R' α 0 0 (by simp), mapCochainComplexSingleFunctor_hom_app_f_zero,
    Functor.mapHomologicalComplex_map_f, π'_f_zero, π'_f_zero, ← hα]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]

/-- The extension of `α` carries the morphism to a shifted single complex given by a cocycle `f`
to the one given by the composite of `α` and `F(f)`. -/
private lemma mapComparison_comp_map {n m : ℕ} (f : R.complex.X n ⟶ Y) (h₁ h₂ h₃ h₄) :
    mapComparison R F R' α ≫ (F.mapHomologicalComplex _).map (Cocycle.equivHomShift.symm
        (Cocycle.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f) (n := n) h₁ (-m) h₂ h₃)) ≫
      ((F.mapHomologicalComplex _).commShiftIso (n : ℤ)).hom.app _ ≫
      ((F.mapCochainComplexSingleFunctor 0).hom.app Y)⟦(n : ℤ)⟧' =
    Cocycle.equivHomShift.symm (Cocycle.toSingleMk
      ((R'.cochainComplexXIso (-n) n rfl).hom ≫ α.f n ≫ F.map f) (n := n) h₁ (-m) h₂ h₄) := by
  ext i
  by_cases hi : i = -n
  · subst hi
    simp only [Functor.comp_obj, shiftFunctor_obj_X', Cocycle.equivHomShift_symm_apply,
      HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_X,
      mapComparison_f R F R' α n _ rfl, Functor.mapHomologicalComplex_map_f, Cocycle.homOf_f,
      Cocycle.rightShift_coe, Cocycle.toSingleMk_coe,
      Cochain.rightShift_v _ _ _ (zero_add (n : ℤ)) (-n) (-n) (add_zero _) 0 (by simp),
      shiftFunctor_obj_X, Cochain.toSingleMk_v, Category.assoc, shiftFunctorObjXIso,
      Functor.map_comp, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      shiftFunctor_map_f', Category.id_comp, Iso.inv_hom_id_map_assoc, Iso.cancel_iso_hom_left]
    congr 2
    have key (j : ℤ) (hj : j = 0) :
        F.map (HomologicalComplex.XIsoOfEq ((singleFunctor C 0).obj Y) hj).inv ≫
          ((F.mapCochainComplexSingleFunctor 0).hom.app Y).f j =
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj Y)).inv ≫
          (HomologicalComplex.XIsoOfEq ((singleFunctor D 0).obj (F.obj Y)) hj).inv := by
      subst hj
      simp [mapCochainComplexSingleFunctor_hom_app_f_zero]
    rw [key]
    exact Iso.inv_hom_id_map_assoc _ _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F.obj Y) (i + n) (by lia)).eq_of_tgt
      _ _

end Cochain

section Derived

/-- After precomposition with the resolution, the class of a cocycle is the image in the derived
category of the morphism of complexes that the cocycle defines. -/
private lemma Q_map_π'_comp_extMk_hom [HasExt.{w} C] [HasDerivedCategory.{w'} C] {n : ℕ}
    (f : R.complex.X n ⟶ Y) (m : ℕ) (hm : n + 1 = m) (hf : R.complex.d m n ≫ f = 0) :
    (DerivedCategory.Q.map R.π' ≫ (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X) ≫
        (R.extMk f m hm hf).hom =
      ShiftedHom.map (Cocycle.equivHomShift.symm
          (Cocycle.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f) (by simp) (-m)
            (by lia) (by simpa [cochainComplex_d _ _ _ _ _ rfl rfl]))) DerivedCategory.Q ≫
        ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Y)⟦(n : ℤ)⟧' := by
  rw [extMk_hom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc, Iso.inv_hom_id_app_assoc]
  exact IsIso.hom_inv_id_assoc _ _

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- `mapDerivedCategorySingleFunctor` in terms of the comparison of single complexes. -/
private lemma map_singleFunctorIsoCompQ_inv_comp_mapDerivedCategorySingleFunctor_hom
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (Z : C) :
    F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Z) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app Z =
    F.mapDerivedCategoryFactors.hom.app ((singleFunctor C 0).obj Z) ≫
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Z) ≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app (F.obj Z) := by
  have h : F.mapDerivedCategoryFactors.inv.app ((singleFunctor C 0).obj Z) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app Z =
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Z) :=
    F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app Z
  rw [← h]
  -- `singleFunctorIsoCompQ` is the identity.
  refine ((congrArg (· ≫ _) (F.mapDerivedCategory.map_id _)).trans (Category.id_comp _)).trans
    (Eq.symm ?_)
  exact (congrArg (F.mapDerivedCategoryFactors.hom.app _ ≫ ·) (Category.comp_id _)).trans
    (Iso.hom_inv_id_app_assoc F.mapDerivedCategoryFactors _ _)

/-- The same comparison, solved for the inverse of `mapDerivedCategorySingleFunctor`. -/
private lemma Q_map_comp_mapDerivedCategorySingleFunctor_inv
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (Z : C) :
    DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Z) ≫
      (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app (F.obj Z) ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app Z =
    F.mapDerivedCategoryFactors.inv.app ((singleFunctor C 0).obj Z) ≫
      F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Z) := by
  rw [← cancel_mono ((F.mapDerivedCategorySingleFunctor 0).hom.app Z), Category.assoc,
    Category.assoc, Category.assoc,
    map_singleFunctorIsoCompQ_inv_comp_mapDerivedCategorySingleFunctor_hom]
  exact (congrArg (fun t ↦ _ ≫ _ ≫ t)
    ((F.mapDerivedCategorySingleFunctor 0).inv_hom_id_app Z)).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Iso.inv_hom_id_app_assoc F.mapDerivedCategoryFactors _ _).symm)

variable [HasExt.{w} C] [HasExt.{w'} D] (R' : ProjectiveResolution (F.obj X))
  (α : R'.complex ⟶ (F.mapHomologicalComplex _).obj R.complex)

attribute [local instance] HasDerivedCategory.standard in
/-- **Exact functors on classes of cocycles.** Let `R` be a projective resolution of `X`, `R'` a
projective resolution of `F(X)`, for an exact functor `F`, and `α : R' ⟶ F(R)` a chain map over the
identity of `F(X)`. Then `F` sends the class in `Extⁿ(X, Y)` of a cocycle `f : Rₙ ⟶ Y` to the class
in `Extⁿ(F(X), F(Y))` of the cocycle `R'ₙ ⟶ F(Rₙ) ⟶ F(Y)`. -/
theorem mapExactFunctor_extMk (hα : α.f 0 ≫ F.map (R.π.f 0) = R'.π.f 0) {n : ℕ}
    (f : R.complex.X n ⟶ Y) (m : ℕ) (hm : n + 1 = m) (hf : R.complex.d m n ≫ f = 0) :
    (R.extMk f m hm hf).mapExactFunctor F = R'.extMk (α.f n ≫ F.map f) m hm (by
      have h := α.comm m n
      rw [Functor.mapHomologicalComplex_obj_d] at h
      rw [← reassoc_of% h, ← F.map_comp, hf, F.map_zero, comp_zero]) := by
  ext
  rw [← cancel_epi (DerivedCategory.Q.map R'.π' ≫
    (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app _), Q_map_π'_comp_extMk_hom,
    Ext.mapExactFunctor_hom]
  let Φ := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let fac := F.mapDerivedCategoryFactors
  have h₁ := congrArg DerivedCategory.Q.map (mapComparison_comp_π' R F R' α hα)
  have h₂ := congrArg (ShiftedHom.map · DerivedCategory.Q)
    (mapComparison_comp_map R F R' α (m := m) f (by simp) (by lia)
      (by simpa [cochainComplex_d _ _ _ m n rfl rfl]) (by
        have h := α.comm m n
        rw [Functor.mapHomologicalComplex_obj_d] at h
        simp [cochainComplex_d _ _ _ m n rfl rfl, ← reassoc_of% h, ← F.map_comp, hf]))
  have h₄ := congrArg F.mapDerivedCategory.map (R.Q_map_π'_comp_extMk_hom f m hm hf)
  -- `z` is the morphism of complexes that the cocycle `f` defines.
  set z : ShiftedHom R.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ) :=
    Cocycle.equivHomShift.symm
      (Cocycle.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f) _ (-m) _ _)
  have h₃ := ShiftedHom.map_naturality z fac.hom
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map, Functor.map_comp,
    Category.assoc, Functor.commShiftIso_comp_hom_app, Functor.comp_map] at h₁ h₂ h₃ h₄ ⊢
  have hπ : DerivedCategory.Q.map (Φ.map R.π') ≫ fac.inv.app ((singleFunctor C 0).obj X) =
      fac.inv.app _ ≫ F.mapDerivedCategory.map (DerivedCategory.Q.map R.π') :=
    fac.inv.naturality R.π'
  rw [← reassoc_of% h₁, reassoc_of% (Q_map_comp_mapDerivedCategorySingleFunctor_inv F X),
    reassoc_of% hπ, reassoc_of% h₄,
    Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp,
    map_singleFunctorIsoCompQ_inv_comp_mapDerivedCategorySingleFunctor_hom]
  simp only [Functor.map_comp]
  rw [reassoc_of% h₃, Iso.inv_hom_id_app_assoc]
  let s := (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app (F.obj Y)
  have h₅ := (DerivedCategory.Q.commShiftIso_hom_naturality
    ((F.mapCochainComplexSingleFunctor 0).hom.app Y) (n : ℤ)).symm =≫ s⟦(n : ℤ)⟧'
  have h₆ := h₂ =≫ s⟦(n : ℤ)⟧'
  simp only [Category.assoc] at h₅ h₆
  exact (congrArg (fun t ↦ DerivedCategory.Q.map (mapComparison R F R' α) ≫
    DerivedCategory.Q.map (Φ.map z) ≫
      DerivedCategory.Q.map ((Φ.commShiftIso (n : ℤ)).hom.app _) ≫ t) h₅).trans h₆

end Derived

end CategoryTheory.ProjectiveResolution
