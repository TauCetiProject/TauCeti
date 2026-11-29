/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.CochainComplex.Plus.InjectiveResolution
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.Basic

import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Bounded-below right derived functors from adapted resolutions

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives, and let `F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`
be Mathlib's bounded-below right derived functor. This file develops the resolution-computation
and left t-exactness API for `F.rightDerivedFunctorPlus` (complementing the adapted-complex
derived-unit invertibility theorem `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app` in
`TauCeti/Algebra/Homology/DerivedCategory/RightDerivedFunctor/Plus.lean`):

* **Derived-unit invertibility on injective complexes:** `F.rightDerivedFunctorPlusUnit.app K` is an
  isomorphism for every bounded-below complex `K` of injective objects
  (`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app_of_injective`).
* **Computation from resolutions:** for any quasi-isomorphism `ι : K ⟶ L` in
  `CochainComplex.Plus C` with `[IsIso (F.rightDerivedFunctorPlusUnit.app L)]`,
  `F.rightDerivedFunctorPlus.obj (Q.obj K) ≅ Q.obj (F(L))`
  (`CategoryTheory.Functor.rightDerivedFunctorPlusObjIsoOfResolution`), with naturality,
  shift compatibility
  (`CategoryTheory.Functor.rightDerivedFunctorPlusObjIsoOfResolution_hom_commShift`),
  cohomology computation
  (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyObjIsoOfResolution`), and a functorial
  version (`CategoryTheory.Functor.rightDerivedFunctorPlusIsoOfResolution`) with
  `NatTrans.CommShift`.
* **Left t-exactness and truncation:** `F.rightDerivedFunctorPlus` preserves
  `DerivedCategory.Plus.IsGE b` for every `b : ℤ`
  (`CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj`), the truncation inclusion induces a
  natural isomorphism `τ≤n RF⁺ τ≤n ≅ τ≤n RF⁺`
  (`CategoryTheory.Functor.truncLECompRightDerivedFunctorPlusCompTruncLEIso`), and applying
  `F.rightDerivedFunctorPlus` to `τ≤n X ⟶ X` induces an isomorphism on `Hᵐ` for `m ≤ n`
  (`CategoryTheory.Functor.isIso_homologyFunctor_map_rightDerivedFunctorPlus_map_truncLEι_app`).

Exact-functor comparison and degree-zero recovery of classical right derived functors `RⁿF` are
proved in `TauCeti/Algebra/Homology/DerivedCategory/Plus/Comparison.lean`.

## References

* `TauCeti/CategoryTheory/Abelian/AcyclicResolution.lean`, the formal source whose
  resolution-isomorphism API is adapted here to `CochainComplex.Plus` and `DerivedCategory.Plus`.
* `TauCeti/Algebra/Homology/DerivedCategory/RightDerivedFunctor/Plus.lean`, which proves
  `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app` for adapted complexes.
* The Stacks Project, Derived Categories, §13.15–§13.16 (tags 05T8, 015E).
* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Grundlehren 332, Springer, 2006, §13.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

/-! ### Computation from acyclic resolutions and left t-exactness -/

section Resolution

open scoped CochainComplex.Plus.modelCategoryQuillen

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]

/-- The derived unit `F.rightDerivedFunctorPlusUnit` is an isomorphism on any bounded-below
cochain complex of injective objects. -/
instance isIso_rightDerivedFunctorPlusUnit_app_of_injective
    (K : CochainComplex.Plus C) [∀ n, Injective (K.obj.X n)] :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let K' : HomotopicalAlgebra.FibrantObject (CochainComplex.Plus C) :=
    ⟨K, (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff K).2 inferInstance⟩
  have : IsIso (F.rightDerivedFunctorPlusUnit.app (HomotopicalAlgebra.FibrantObject.ι.obj
      (((CochainComplex.Plus.fibrantObjectEquivalence C).inverse ⋙
        (CochainComplex.Plus.fibrantObjectEquivalence C).functor).obj K'))) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj
        ((CochainComplex.Plus.fibrantObjectEquivalence C).inverse.obj K'))))
  exact (NatTrans.isIso_app_iff_of_iso F.rightDerivedFunctorPlusUnit
    (HomotopicalAlgebra.FibrantObject.ι.mapIso
      ((CochainComplex.Plus.fibrantObjectEquivalence C).counitIso.app K'))).1 this

/-- Shifting preserves invertibility of the derived unit `F.rightDerivedFunctorPlusUnit`. -/
instance isIso_rightDerivedFunctorPlusUnit_app_shift
    (L : CochainComplex.Plus C) (a : ℤ) [IsIso (F.rightDerivedFunctorPlusUnit.app L)] :
    IsIso (F.rightDerivedFunctorPlusUnit.app (L⟦a⟧)) := by
  rw [NatTrans.app_shift F.rightDerivedFunctorPlusUnit a L]
  infer_instance

/-- **Bounded-below right derived functors from acyclic resolutions.** Given a quasi-isomorphism
`ι : K ⟶ L` in `CochainComplex.Plus C` such that `F.rightDerivedFunctorPlusUnit.app L` is an
isomorphism (for instance when `L` is termwise injective or lies in an `F`-adapted class),
`RF⁺(Q(K)) ≅ Q(F(L))`. -/
def rightDerivedFunctorPlusObjIsoOfResolution
    {K L : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L) :=
  F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map ι)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app L)).symm

/-- For any morphism `φ : L ⟶ M` in `CochainComplex.Plus C`, composing
`(F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom` with `Q.map (F(φ))` and
`F.rightDerivedFunctorPlusUnit.app M` equals `RF⁺(Q(ι ≫ φ))`. -/
@[reassoc]
lemma rightDerivedFunctorPlusObjIsoOfResolution_hom_comp
    {K L M : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] (φ : L ⟶ M) :
    (F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map φ) ≫
        F.rightDerivedFunctorPlusUnit.app M =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (ι ≫ φ)) := by
  dsimp [rightDerivedFunctorPlusObjIsoOfResolution]
  have hnat := F.rightDerivedFunctorPlusUnit.naturality φ
  simp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [Category.assoc, hnat, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]

/-- Composing `(F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom` with
`F.rightDerivedFunctorPlusUnit.app L` recovers `RF⁺(Q(ι))`. -/
@[simp, reassoc (attr := simp)]
lemma rightDerivedFunctorPlusObjIsoOfResolution_hom_comp_unit
    {K L : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] :
    (F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom ≫
        F.rightDerivedFunctorPlusUnit.app L =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ι) := by
  dsimp [rightDerivedFunctorPlusObjIsoOfResolution]
  simp

/-- Naturality of `rightDerivedFunctorPlusObjIsoOfResolution` in morphisms of resolved complexes
whose comparison square commutes in `DerivedCategory.Plus C`. -/
@[reassoc]
lemma rightDerivedFunctorPlusObjIsoOfResolution_hom_naturality
    {K K' L L' : CochainComplex.Plus C}
    (ι : K ⟶ L) [QuasiIso ι.hom] [IsIso (F.rightDerivedFunctorPlusUnit.app L)]
    (κ : K' ⟶ L') [QuasiIso κ.hom] [IsIso (F.rightDerivedFunctorPlusUnit.app L')]
    (f : K ⟶ K') (φ : L ⟶ L')
    (hφ : DerivedCategory.Plus.Q.map (ι ≫ φ) = DerivedCategory.Plus.Q.map (f ≫ κ)) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (F.rightDerivedFunctorPlusObjIsoOfResolution κ).hom =
      (F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map φ) := by
  rw [← cancel_mono (F.rightDerivedFunctorPlusUnit.app L'), Category.assoc, Category.assoc,
    F.rightDerivedFunctorPlusObjIsoOfResolution_hom_comp ι φ, hφ,
    Functor.map_comp, Functor.map_comp,
    F.rightDerivedFunctorPlusObjIsoOfResolution_hom_comp_unit]

/-- Shift compatibility square for `rightDerivedFunctorPlusObjIsoOfResolution`: shifting the
resolution isomorphism intertwines the shift comparisons of `Q ⋙ RF⁺` and `F⁺ ⋙ Q` with the
resolution isomorphism of the shifted morphism `ι⟦a⟧'`. -/
@[reassoc]
lemma rightDerivedFunctorPlusObjIsoOfResolution_hom_commShift
    {K L : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] (a : ℤ) :
    ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus).commShiftIso a).hom.app K ≫
        ((F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom)⟦a⟧' =
      (F.rightDerivedFunctorPlusObjIsoOfResolution (ι⟦a⟧')).hom ≫
        ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).commShiftIso a).hom.app L := by
  rw [← cancel_mono ((F.rightDerivedFunctorPlusUnit.app L)⟦a⟧'),
    Category.assoc, Category.assoc, ← Functor.map_comp,
    rightDerivedFunctorPlusObjIsoOfResolution_hom_comp_unit,
    NatTrans.shift_app_comm F.rightDerivedFunctorPlusUnit a L, ← Category.assoc,
    rightDerivedFunctorPlusObjIsoOfResolution_hom_comp_unit]
  exact (Functor.commShiftIso_hom_naturality
    (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus) ι a).symm

/-- Cohomology of `RF⁺(Q(K))` computed by a resolution `ι : K ⟶ L` on which the derived unit is
an isomorphism. -/
def rightDerivedFunctorPlusHomologyObjIsoOfResolution
    {K L : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] (m : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D m).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≅
      ((F.mapHomologicalComplex _).obj L.obj).homology m :=
  (DerivedCategory.Plus.homologyFunctor D m).mapIso
      (F.rightDerivedFunctorPlusObjIsoOfResolution ι) ≪≫
    (TauCeti.DerivedCategory.Plus.homologyFunctorFactors D m).app
      (F.mapCochainComplexPlus.obj L)

/-- Characterizing formula for `(F.rightDerivedFunctorPlusHomologyObjIsoOfResolution ι m).hom`. -/
@[reassoc]
lemma rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom
    {K L : CochainComplex.Plus C} (ι : K ⟶ L) [QuasiIso ι.hom]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] (m : ℤ) :
    (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution ι m).hom =
      (DerivedCategory.Plus.homologyFunctor D m).map
          (F.rightDerivedFunctorPlusObjIsoOfResolution ι).hom ≫
        (TauCeti.DerivedCategory.Plus.homologyFunctorFactors D m).hom.app
          (F.mapCochainComplexPlus.obj L) :=
  (rfl)

/-- Naturality of `rightDerivedFunctorPlusHomologyObjIsoOfResolution` in morphisms of resolved
complexes whose comparison square commutes in `DerivedCategory.Plus C`. -/
@[reassoc]
lemma rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom_naturality
    {K K' L L' : CochainComplex.Plus C}
    (ι : K ⟶ L) [QuasiIso ι.hom] [IsIso (F.rightDerivedFunctorPlusUnit.app L)]
    (κ : K' ⟶ L') [QuasiIso κ.hom] [IsIso (F.rightDerivedFunctorPlusUnit.app L')]
    (f : K ⟶ K') (φ : L ⟶ L')
    (hφ : DerivedCategory.Plus.Q.map (ι ≫ φ) = DerivedCategory.Plus.Q.map (f ≫ κ)) (m : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D m).map
          (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
        (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution κ m).hom =
      (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution ι m).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ.hom) m := by
  have h1 := congrArg (DerivedCategory.Plus.homologyFunctor D m).map
    (F.rightDerivedFunctorPlusObjIsoOfResolution_hom_naturality ι κ f φ hφ)
  simp only [Functor.map_comp] at h1
  have h2 := (TauCeti.DerivedCategory.Plus.homologyFunctorFactors D m).hom.naturality
    (F.mapCochainComplexPlus.map φ)
  simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_map,
    Functor.mapCochainComplexPlus_map_hom, HomologicalComplex.homologyFunctor_map] at h2
  rw [rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom,
    rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom, reassoc_of% h1, h2, Category.assoc]

/-- A functorial resolution `ι : 𝟭 _ ⟶ R` on `CochainComplex.Plus C` on whose values the derived
unit is an isomorphism computes `Q ⋙ F.rightDerivedFunctorPlus` naturally. -/
def rightDerivedFunctorPlusIsoOfResolution
    (R : CochainComplex.Plus C ⥤ CochainComplex.Plus C)
    (ι : 𝟭 (CochainComplex.Plus C) ⟶ R) [∀ K, QuasiIso (ι.app K).hom]
    [∀ K, IsIso (F.rightDerivedFunctorPlusUnit.app (R.obj K))] :
    DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ≅
      R ⋙ F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  have : IsIso (Functor.whiskerRight ι
      (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun K ↦ by
      dsimp
      infer_instance
  have : IsIso (Functor.whiskerLeft R F.rightDerivedFunctorPlusUnit) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun K ↦ by
      dsimp
      infer_instance
  (Functor.leftUnitor (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus)).symm ≪≫
    asIso (Functor.whiskerRight ι
      (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus)) ≪≫
    (asIso (Functor.whiskerLeft R F.rightDerivedFunctorPlusUnit)).symm

/-- Each component of `rightDerivedFunctorPlusIsoOfResolution` is the objectwise resolution
isomorphism. -/
@[simp]
lemma rightDerivedFunctorPlusIsoOfResolution_app
    (R : CochainComplex.Plus C ⥤ CochainComplex.Plus C)
    (ι : 𝟭 (CochainComplex.Plus C) ⟶ R) [∀ K, QuasiIso (ι.app K).hom]
    [∀ K, IsIso (F.rightDerivedFunctorPlusUnit.app (R.obj K))] (K : CochainComplex.Plus C) :
    (F.rightDerivedFunctorPlusIsoOfResolution R ι).app K =
      F.rightDerivedFunctorPlusObjIsoOfResolution (ι.app K) := by
  ext
  simp [rightDerivedFunctorPlusIsoOfResolution, rightDerivedFunctorPlusObjIsoOfResolution]

instance
    (R : CochainComplex.Plus C ⥤ CochainComplex.Plus C)
    (ι : 𝟭 (CochainComplex.Plus C) ⟶ R) [∀ K, QuasiIso (ι.app K).hom]
    [∀ K, IsIso (F.rightDerivedFunctorPlusUnit.app (R.obj K))]
    [R.CommShift ℤ] [NatTrans.CommShift ι ℤ] :
    NatTrans.CommShift (F.rightDerivedFunctorPlusIsoOfResolution R ι).hom ℤ := by
  have : IsIso (Functor.whiskerLeft R F.rightDerivedFunctorPlusUnit) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun K ↦ by
      dsimp
      infer_instance
  have := NatTrans.CommShift.of_isIso (A := ℤ)
    (Functor.whiskerLeft R F.rightDerivedFunctorPlusUnit)
  dsimp [rightDerivedFunctorPlusIsoOfResolution]
  infer_instance

/-- `F.rightDerivedFunctorPlus` is left t-exact: if `X` is cohomologically concentrated in degrees
`≥ b`, then so is `F.rightDerivedFunctorPlus.obj X`. -/
instance isGE_rightDerivedFunctorPlus_obj (X : DerivedCategory.Plus C) (b : ℤ) [X.IsGE b] :
    (F.rightDerivedFunctorPlus.obj X).IsGE b := by
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X b
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have : K.obj.IsStrictlyGE b := by
    rw [Functor.mapCochainComplexPlus_obj_obj]
    infer_instance
  have : (F.mapCochainComplexPlus.obj K).obj.IsStrictlyGE b := by
    rw [Functor.mapCochainComplexPlus_obj_obj]
    infer_instance
  have : ((CochainComplex.Plus.ι D ⋙ DerivedCategory.Q).obj
      (F.mapCochainComplexPlus.obj K)).IsGE b := by
    rw [Functor.comp_obj, ObjectProperty.ι_obj, DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have hQ : ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj K).IsGE b := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    exact DerivedCategory.TStructure.t.isGE_of_iso
      ((DerivedCategory.Plus.QCompιIso D).app (F.mapCochainComplexPlus.obj K)).symm b
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e) b

/-- Because `F.rightDerivedFunctorPlus` is left t-exact, applying `τ≤n` to
`F.rightDerivedFunctorPlus.map ((τ≤n).app X)` yields an isomorphism. -/
instance isIso_truncLE_map_rightDerivedFunctorPlus_map_truncLEι_app
    (X : DerivedCategory.Plus C) (n : ℤ) :
    IsIso ((DerivedCategory.Plus.TStructure.t.truncLE n).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X))) := by
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj
    ((DerivedCategory.Plus.TStructure.t.triangleLEGT n).obj X)
  have hT := F.rightDerivedFunctorPlus.map_distinguished _
    (DerivedCategory.Plus.TStructure.t.triangleLEGT_distinguished n X)
  have h₃ : DerivedCategory.Plus.TStructure.t.IsGE T.obj₃ (n + 1) := by
    simp only [T, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₃,
      Triangulated.TStructure.triangleLEGT_obj_obj₃]
    infer_instance
  simpa only [T, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₁,
    Pretriangulated.Triangle.mk_obj₂, Pretriangulated.Triangle.mk_mor₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₂,
    Triangulated.TStructure.triangleLEGT_obj_mor₁] using
    DerivedCategory.Plus.TStructure.t.isIso₁_truncLE_map_of_isGE T hT n (n + 1) rfl h₃

/-- For any `n : ℤ`, `τ≤n ⋙ F.rightDerivedFunctorPlus ⋙ τ≤n` is naturally isomorphic to
`F.rightDerivedFunctorPlus ⋙ τ≤n` via the truncation inclusion `τ≤n ⟶ 𝟭`. -/
def truncLECompRightDerivedFunctorPlusCompTruncLEIso (n : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncLE n ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.TStructure.t.truncLE n ≅
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.TStructure.t.truncLE n :=
  have : IsIso (Functor.whiskerRight (DerivedCategory.Plus.TStructure.t.truncLEι n)
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.TStructure.t.truncLE n)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X ↦ by
      dsimp
      infer_instance
  asIso (Functor.whiskerRight (DerivedCategory.Plus.TStructure.t.truncLEι n)
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.TStructure.t.truncLE n)) ≪≫
    Functor.leftUnitor _

/-- Component formula for `truncLECompRightDerivedFunctorPlusCompTruncLEIso`. -/
@[simp]
lemma truncLECompRightDerivedFunctorPlusCompTruncLEIso_hom_app
    (n : ℤ) (X : DerivedCategory.Plus C) :
    (F.truncLECompRightDerivedFunctorPlusCompTruncLEIso n).hom.app X =
      (DerivedCategory.Plus.TStructure.t.truncLE n).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X)) := by
  dsimp [truncLECompRightDerivedFunctorPlusCompTruncLEIso]
  simp

private lemma isIso_homologyFunctor_map_truncLEι_app
    (Y : DerivedCategory.Plus D) {n m : ℤ} (hm : m ≤ n) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app Y)) := by
  let T := DerivedCategory.Plus.ι.mapTriangle.obj
    ((DerivedCategory.Plus.TStructure.t.triangleLEGT n).obj Y)
  have hT := DerivedCategory.Plus.ι.map_distinguished _
    (DerivedCategory.Plus.TStructure.t.triangleLEGT_distinguished n Y)
  have h₃ : DerivedCategory.TStructure.t.IsGE T.obj₃ (n + 1) := by
    simp only [T, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₃,
      Triangulated.TStructure.triangleLEGT_obj_obj₃]
    infer_instance
  have : IsIso ((DerivedCategory.TStructure.t.truncLT (n + 1)).map T.mor₁) :=
    DerivedCategory.TStructure.t.isIso₁_truncLT_map_of_isGE T hT (n + 1) h₃
  have hnat := congrArg (DerivedCategory.homologyFunctor D m).map
    ((DerivedCategory.TStructure.t.truncLTι (n + 1)).naturality T.mor₁)
  simp only [Functor.map_comp, Functor.id_map] at hnat
  have : IsIso ((DerivedCategory.homologyFunctor D m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncLTι_app T.obj₁ (by lia)
  have : IsIso ((DerivedCategory.homologyFunctor D m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₂)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncLTι_app T.obj₂ (by lia)
  have : IsIso ((DerivedCategory.homologyFunctor D m).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁) ≫
      (DerivedCategory.homologyFunctor D m).map T.mor₁) := by
    rw [← hnat]
    infer_instance
  have hiso : IsIso ((DerivedCategory.homologyFunctor D m).map T.mor₁) :=
    IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor D m).map
        ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app T.obj₁)) _
  simpa only [T, DerivedCategory.Plus.homologyFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_obj₁,
    Pretriangulated.Triangle.mk_obj₂, Pretriangulated.Triangle.mk_mor₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₁,
    Triangulated.TStructure.triangleLEGT_obj_obj₂,
    Triangulated.TStructure.triangleLEGT_obj_mor₁] using hiso

/-- For every `m ≤ n`, applying `F.rightDerivedFunctorPlus` to the truncation map `τ≤n X ⟶ X`
induces an isomorphism on cohomology in degree `m`. -/
theorem isIso_homologyFunctor_map_rightDerivedFunctorPlus_map_truncLEι_app
    (X : DerivedCategory.Plus C) (n m : ℤ) (hm : m ≤ n) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D m).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X))) := by
  have hnat := congrArg (DerivedCategory.Plus.homologyFunctor D m).map
    ((DerivedCategory.Plus.TStructure.t.truncLEι n).naturality
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X)))
  simp only [Functor.map_comp, Functor.id_map, Functor.id_obj] at hnat
  rw [← F.truncLECompRightDerivedFunctorPlusCompTruncLEIso_hom_app n X] at hnat
  have : IsIso ((DerivedCategory.Plus.homologyFunctor D m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncLE n).obj X)))) :=
    isIso_homologyFunctor_map_truncLEι_app _ hm
  have : IsIso ((DerivedCategory.Plus.homologyFunctor D m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app
        (F.rightDerivedFunctorPlus.obj X))) :=
    isIso_homologyFunctor_map_truncLEι_app _ hm
  have : IsIso ((DerivedCategory.Plus.homologyFunctor D m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncLE n).obj X))) ≫
      (DerivedCategory.Plus.homologyFunctor D m).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι n).app X))) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((DerivedCategory.Plus.homologyFunctor D m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncLE n).obj X)))) _

end Resolution

end CategoryTheory.Functor
