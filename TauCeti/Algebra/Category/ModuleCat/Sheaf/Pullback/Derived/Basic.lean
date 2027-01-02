/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.KFlat
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedFunctor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat.Stalk
import TauCeti.Algebra.Homology.Functor.RightExact

/-!
# Derived pullback of module sheaves on ringed spaces

For a morphism of ringed spaces with underlying map `f : Y ⟶ X` and ring map `φ`,
`TauCeti.SheafOfModules.derivedPullback φ` is the left derived functor of pullback
on unbounded complexes. The comparison `derivedPullbackCounit` with termwise pullback
is an isomorphism on K-flat complexes (`derivedPullbackKFlatIso`).

Pullback preserves quasi-isomorphisms between K-flat complexes. This suffices even
when pullback is not exact.

For a complex `K` which vanishes in degrees `> n`, the comparison `Lf^* K ⟶ f^* K`
(`CategoryTheory.Functor.leftDerivedComparison`) is an isomorphism on homology in degree `n`,
without any flatness (`isIso_homology_map_leftDerivedComparison_app_of_isStrictlyLE`). It also is
in degree `n - 1` if the term of `K` in degree `n` is flat
(`isIso_homology_map_leftDerivedComparison_app_of_flat`). In particular the homology of `Lf^* M` in
degree `0` is `f^* M` for every sheaf of modules `M`
(`homologyZeroDerivedPullbackSingleIso`).

## References

* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ)
-/

public section

noncomputable section

universe u w₁ w₂

open CategoryTheory DerivedCategory MonoidalCategory TopologicalSpace
open CategoryTheory.Limits (PreservesFiniteLimits)
open SheafOfModules (pullback)

namespace TauCeti.SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (ringCatSheaf 𝒪X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (ringCatSheaf 𝒪Y))]

omit [HasDerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪X))] in
/-- Pullback on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
with respect to quasi-isomorphisms. -/
instance hasLeftDerivedFunctor_pullback_mapHomotopyCategory :
    ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ)) :=
  (pullback φ).hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ)

/-- The derived pullback `Lf^* : D(𝒪_X) ⥤ D(𝒪_Y)` along a morphism of ringed spaces: the
left derived functor of the pullback of module sheaves, on unbounded complexes. -/
def derivedPullback :
    DerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪Y)) :=
  ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerived Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ))

/-- The comparison `Lf^* K ⟶ f^* K` of the derived pullback with termwise pullback, natural in
complexes `K` up to homotopy. -/
def derivedPullbackCounit :
    Qh ⋙ derivedPullback φ ⟶ (pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerivedCounit Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ))

/-- The comparison with termwise pullback exhibits the left derived functor. -/
instance : (derivedPullback φ).IsLeftDerivedFunctor (derivedPullbackCounit φ)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ)) := by
  dsimp only [derivedPullback, derivedPullbackCounit]
  infer_instance

/-- On a K-flat complex `P`, the comparison `Lf^* P ⟶ f^* P` is an isomorphism. -/
instance isIso_derivedPullbackCounit_app_quotient_obj
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ)
    [P.IsKFlat] :
    IsIso ((derivedPullbackCounit φ).app ((HomotopyCategory.quotient _ _).obj P)) :=
  Functor.isIso_app_quotient_obj_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ) _ P

/-- On a K-flat complex `P`, the derived pullback is the termwise pullback: `Lf^* P ≅ f^* P`. -/
def derivedPullbackKFlatIso
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullback φ).obj (Q.obj P) ≅
      Q.obj (((pullback φ).mapHomologicalComplex (.up ℤ)).obj P) :=
  Functor.leftDerivedKFlatIso (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ)
    (derivedPullbackCounit φ) P

/-- On a K-flat complex `P`, the comparison `Lf^* P ⟶ f^* P` is an isomorphism. -/
instance isIso_leftDerivedComparison_derivedPullbackCounit_app
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    IsIso ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app P) :=
  Functor.isIso_leftDerivedComparison_app_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ) _ P

/-- The forward morphism of `derivedPullbackKFlatIso` is the comparison `Lf^* P ⟶ f^* P`. -/
@[simp]
lemma derivedPullbackKFlatIso_hom
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullbackKFlatIso φ P).hom =
      (Functor.leftDerivedComparison (derivedPullbackCounit φ)).app P :=
  Functor.leftDerivedKFlatIso_hom _ _ P

/-- The inverse morphism of `derivedPullbackKFlatIso` is the inverse of the comparison
`Lf^* P ⟶ f^* P`, between the identifications of `DerivedCategory.Q` with the quotient functor
followed by `DerivedCategory.Qh`. -/
@[simp]
lemma derivedPullbackKFlatIso_inv
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullbackKFlatIso φ P).inv =
      (quotientCompQhIso _).inv.app (((pullback φ).mapHomologicalComplex (.up ℤ)).obj P) ≫
        Qh.map (((pullback φ).mapHomotopyCategoryFactors (.up ℤ)).hom.app P) ≫
        inv ((derivedPullbackCounit φ).app ((HomotopyCategory.quotient _ _).obj P)) ≫
        (derivedPullback φ).map ((quotientCompQhIso _).hom.app P) :=
  Functor.leftDerivedKFlatIso_inv _ _ P

/-- The isomorphisms `Lf^* P ≅ f^* P` on K-flat complexes are natural: for a morphism
`g : P ⟶ P'` of K-flat complexes, `Lf^*` acts on `Q.map g` as `f^*` acts termwise on `g`. -/
@[reassoc]
lemma derivedPullbackKFlatIso_hom_naturality
    {P P' : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ} [P.IsKFlat]
    [P'.IsKFlat] (g : P ⟶ P') :
    (derivedPullback φ).map (Q.map g) ≫ (derivedPullbackKFlatIso φ P').hom =
      (derivedPullbackKFlatIso φ P).hom ≫
        Q.map (((pullback φ).mapHomologicalComplex (.up ℤ)).map g) :=
  Functor.leftDerivedKFlatIso_hom_naturality _ _ g

/-! ### Homology in the top degrees -/

/-- If `π : P ⟶ K` is a quasi-isomorphism from a K-flat complex, the comparison `Lf^* K ⟶ f^* K` is
an isomorphism on homology in degree `n` as soon as `f^* π` is a quasi-isomorphism in degree `n`. -/
private lemma isIso_homology_map_leftDerivedComparison_app
    {P K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ} [P.IsKFlat] (π : P ⟶ K)
    [QuasiIso π] (n : ℤ)
    (h : QuasiIsoAt (((pullback φ).mapHomologicalComplex (.up ℤ)).map π) n) :
    IsIso ((homologyFunctor _ n).map
      ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app K)) := by
  have : IsIso (Q.map π) := inferInstance
  have h₂ : IsIso ((homologyFunctor _ n).map
      (Q.map (((pullback φ).mapHomologicalComplex (.up ℤ)).map π))) := by
    rw [← Functor.comp_map, NatIso.isIso_map_iff (homologyFunctorFactors _ n)]
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 h
  have hnat := (homologyFunctor _ n).congr_map
    ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).naturality π)
  rw [Functor.map_comp, Functor.map_comp, Functor.comp_map, Functor.comp_map] at hnat
  refine IsIso.of_isIso_fac_left hnat

/-- For a complex `K` which vanishes in degrees `> n`, the comparison `Lf^* K ⟶ f^* K` is an
isomorphism on homology in degree `n`. -/
theorem isIso_homology_map_leftDerivedComparison_app_of_isStrictlyLE
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    IsIso ((homologyFunctor _ n).map
      ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app K)) := by
  obtain ⟨P, π, _, -, _, _⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE K n
  exact isIso_homology_map_leftDerivedComparison_app φ π n
    ((pullback φ).quasiIsoAt_mapHomologicalComplex_map_of_isStrictlyLE π n)

/-- Let `K` be a complex which vanishes in degrees `> m = n + 1`. If the term `K.X m` is flat, the
comparison `Lf^* K ⟶ f^* K` is an isomorphism on homology in degree `n`. -/
theorem isIso_homology_map_leftDerivedComparison_app_of_flat
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) {n m : ℤ} (hnm : n + 1 = m)
    [K.IsStrictlyLE m] [PreservesFiniteLimits (tensorLeft (K.X m))] :
    IsIso ((homologyFunctor _ n).map
      ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app K)) := by
  obtain ⟨P, π, _, -, _, _⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE K m
  refine isIso_homology_map_leftDerivedComparison_app φ π n
    ((pullback φ).quasiIsoAt_mapHomologicalComplex_map_of_mono_map π hnm fun A B i p w hS ↦ ?_)
  exact (shortExact_map_pullback_of_flat_X₃ φ hS fun y ↦
    SheafOfModules.flat_stalkFunctor_obj 𝒪X (f y) (K.X m)).mono_f

/-- **The derived pullback in degree `0` is the pullback**: for a sheaf of modules `M`, the homology
sheaf of `Lf^* M` in degree `0` is `f^* M`. The isomorphism is induced by the comparison of the
derived with the termwise pullback, and it is natural in `M`. -/
def homologyZeroDerivedPullbackSingleIso :
    DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf 𝒪X)) 0 ⋙ derivedPullback φ ⋙
      homologyFunctor _ 0 ≅ pullback φ :=
  let H := homologyFunctor (SheafOfModules.{u} (ringCatSheaf 𝒪Y)) 0
  let S := HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ) 0
  let F := (pullback φ).mapHomologicalComplex (.up ℤ)
  have (M : SheafOfModules.{u} (ringCatSheaf 𝒪X)) : IsIso ((Functor.whiskerLeft S
      (Functor.whiskerRight (Functor.leftDerivedComparison (derivedPullbackCounit φ)) H)).app M) :=
    isIso_homology_map_leftDerivedComparison_app_of_isStrictlyLE φ (S.obj M) 0
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft S
      (Functor.whiskerRight (Functor.leftDerivedComparison (derivedPullbackCounit φ)) H))
  Functor.isoWhiskerRight (singleFunctorIsoCompQ _ 0) (derivedPullback φ ⋙ H) ≪≫
    asIso (Functor.whiskerLeft S
      (Functor.whiskerRight (Functor.leftDerivedComparison (derivedPullbackCounit φ)) H)) ≪≫
    Functor.isoWhiskerLeft (S ⋙ F) (homologyFunctorFactors _ 0) ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex (pullback φ) (.up ℤ) 0)
      (HomologicalComplex.homologyFunctor _ _ 0) ≪≫
    Functor.isoWhiskerLeft (pullback φ) (HomologicalComplex.homologyFunctorSingleIso _ _ 0)

/-- The isomorphism `homologyZeroDerivedPullbackSingleIso` is the homology in degree `0` of the
comparison `Lf^* K ⟶ f^* K` for `K` the complex with the single term `M` in degree `0`. -/
lemma homologyZeroDerivedPullbackSingleIso_hom_app
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    (homologyZeroDerivedPullbackSingleIso φ).hom.app M =
      (homologyFunctor _ 0).map ((derivedPullback φ).map ((singleFunctorIsoCompQ _ 0).hom.app M) ≫
        (Functor.leftDerivedComparison (derivedPullbackCounit φ)).app
          ((HomologicalComplex.single _ (.up ℤ) 0).obj M)) ≫
      (homologyFunctorFactors _ 0).hom.app _ ≫
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex (pullback φ) (.up ℤ) 0).hom.app M) 0 ≫
      (HomologicalComplex.homologyFunctorSingleIso _ _ 0).hom.app _ := by
  simp [homologyZeroDerivedPullbackSingleIso]

/-- Let `q` be a morphism from a complex `K` to a sheaf of modules `M` in degree `0`, for instance
a resolution of `M`. On the homology of `Lf^* K` in degree `0`, the map induced by `q` followed by
the isomorphism `homologyZeroDerivedPullbackSingleIso` is the comparison `Lf^* K ⟶ f^* K` followed
by the map induced by `f^* q`. -/
lemma map_comp_homologyZeroDerivedPullbackSingleIso_hom_app
    {K : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ}
    {M : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (q : K ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj M) :
    (homologyFunctor _ 0).map
        ((derivedPullback φ).map (Q.map q ≫ (singleFunctorIsoCompQ _ 0).inv.app M)) ≫
        (homologyZeroDerivedPullbackSingleIso φ).hom.app M =
      (homologyFunctor _ 0).map
          ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app K) ≫
        (homologyFunctorFactors _ 0).hom.app _ ≫
        HomologicalComplex.homologyMap (((pullback φ).mapHomologicalComplex (.up ℤ)).map q ≫
          (HomologicalComplex.singleMapHomologicalComplex (pullback φ) (.up ℤ) 0).hom.app M) 0 ≫
        (HomologicalComplex.homologyFunctorSingleIso _ _ 0).hom.app _ := by
  have h₁ := (Functor.leftDerivedComparison (derivedPullbackCounit φ)).naturality q
  have h₂ := (homologyFunctorFactors _ 0).hom.naturality
    (((pullback φ).mapHomologicalComplex (.up ℤ)).map q)
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h₁ h₂
  -- `singleFunctorIsoCompQ` cancels, so that the left hand side is the comparison for `M` after `q`
  have h₃ : (Q.map q ≫ (singleFunctorIsoCompQ _ 0).inv.app M) ≫
      (singleFunctorIsoCompQ _ 0).hom.app M = Q.map q := by
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  -- by naturality (`h₁` and `h₂`) `q` moves past the comparison and past `homologyFunctorFactors`
  rw [homologyZeroDerivedPullbackSingleIso_hom_app, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, h₃, h₁, Functor.map_comp_assoc, reassoc_of% h₂,
    HomologicalComplex.homologyMap_comp, Category.assoc]

end TauCeti.SheafOfModules
