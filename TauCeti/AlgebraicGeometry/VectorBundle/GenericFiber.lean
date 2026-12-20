/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The generic fiber of a finite locally free sheaf on an integral scheme

Let `X` be an integral scheme with function field `k(X)`, and let `η : Spec k(X) ⟶ X` be the
canonical morphism from the spectrum of the generic stalk. Pulling back a finite locally free sheaf
`E` on `X` along `η` and taking global sections produces a finite-dimensional `k(X)`-vector space
`E_η = Γ(Spec k(X), η^* E)`, the *generic fiber* of `E`.

Its dimension equals the rank of `E` at the generic point, and on a free sheaf `𝒪_X^I` it is
canonically isomorphic to `I →₀ k(X)`. Along a dominant morphism `g : Y ⟶ X` of integral schemes,
extending scalars along `g^* : k(X) ⟶ k(Y)` identifies `k(Y) ⊗_{k(X)} E_η` with the generic fiber
of `g^* E`, naturally in `E`, and induces the pullback `pullbackGenericMap g` on rational
generic-fiber morphisms. Finally, the generic-fiber functor is faithful: on every nonempty affine
open `U` of `X`, the sections `Γ(E, U)` are projective over `Γ(X, U)` and therefore inject into
`E_η` (`sectionsToGenericFiber_injective`). This map exhibits `E_η` as the base change
`k(X) ⊗_{Γ(X, U)} Γ(E, U)` (`isBaseChange_sectionsToGenericFiber`).

The generic fiber is strong symmetric monoidal by pullback followed by affine global
sections. The comparison for dominant pullback preserves the unit and tensor products.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X]

/-- The generic fiber functor on finite locally free sheaves over an integral scheme `X`:
pull back along `Spec k(X) ⟶ X` and take global sections, yielding a finite-dimensional
`k(X)`-vector space. -/
@[expose] def genericFiber :
    FiniteLocallyFreeSheaf X ⥤ (finiteProjectiveModules X.functionField).FullSubcategory :=
  pullback (X.fromSpecStalk (genericPoint X)) ⋙ (finiteProjectiveEquiv X.functionField).inverse

variable {X}

/-- The underlying `k(X)`-module of the generic fiber of `E` is `Γ(Spec k(X), η^* E)`. -/
@[simp]
theorem genericFiber_obj_obj (E : FiniteLocallyFreeSheaf X) :
    ((genericFiber X).obj E).obj =
      moduleSpecΓFunctor.obj
        ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj) := by
  simp only [genericFiber, Functor.comp_obj, finiteProjectiveEquiv_inverse_obj_obj,
    pullback_obj_obj]

/-- On morphisms, the generic fiber takes global sections of the pullback along `Spec k(X) ⟶ X`. -/
@[simp]
theorem genericFiber_map_hom {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ((genericFiber X).map f).hom =
      eqToHom (genericFiber_obj_obj E) ≫
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map f.hom) ≫
        eqToHom (genericFiber_obj_obj F).symm := by
  simp only [genericFiber, Functor.comp_map, finiteProjectiveEquiv_inverse_map_hom,
    pullback_map_hom, moduleSpecΓFunctor.map_comp, eqToHom_map]
  -- Both sides are now the same composite; they differ only in the (proof-irrelevant) equality
  -- proofs inside the `eqToHom` factors.
  rfl

/-- The generic fiber of a finite locally free sheaf is finite-dimensional over `k(X)`. -/
instance (E : FiniteLocallyFreeSheaf X) :
    Module.Finite X.functionField ((genericFiber X).obj E).obj :=
  (finiteProjectiveModules_iff.mp ((genericFiber X).obj E).property).1

/-- The dimension of the generic fiber of `E` over `k(X)` equals the rank of `E` at the generic
point. -/
theorem finrank_genericFiber (E : FiniteLocallyFreeSheaf X) :
    Module.finrank X.functionField ((genericFiber X).obj E).obj = E.rank (genericPoint X) := by
  let j := X.fromSpecStalk (genericPoint X)
  let x : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have h : ((pullback j).obj E).rank x = E.rank (genericPoint X) := by
    rw [rank_pullback_apply, Scheme.fromSpecStalk_closedPoint]
  have hfin : Module.finrank X.functionField
      (moduleSpecΓFunctor.obj ((pullback j).obj E).obj) = ((pullback j).obj E).rank x :=
    finrank_moduleSpecΓ ((pullback j).obj E) x
  rw [← h, ← hfin, genericFiber_obj_obj E, pullback_obj_obj]

variable (X) in
/-- The generic fiber of the free sheaf on a finite type `I` is canonically isomorphic to
`I →₀ k(X)`. -/
def genericFiberFreeIso (I : Type u) [Finite I] :
    ((genericFiber X).obj (free X I)).obj ≅
      ModuleCat.of X.functionField (I →₀ X.functionField) :=
  ((finiteProjectiveModules X.functionField).ι.mapIso
      ((finiteProjectiveEquiv X.functionField).inverse.mapIso
        (pullbackFreeIso (X.fromSpecStalk (genericPoint X)) I))) ≪≫
    eqToIso (by simp [free_obj]) ≪≫
    moduleSpecΓFunctorFreeIso (R := X.functionField) I

/-- The forward map of `genericFiberFreeIso X I` takes global sections of `pullbackFreeIso` and
identifies them with `I →₀ k(X)` via `moduleSpecΓFunctorFreeIso`. -/
theorem genericFiberFreeIso_hom (I : Type u) [Finite I] :
    (genericFiberFreeIso X I).hom =
      eqToHom (genericFiber_obj_obj (free X I)) ≫
        moduleSpecΓFunctor.map
          (eqToHom (pullback_obj_obj _ _).symm ≫
            (pullbackFreeIso (X.fromSpecStalk (genericPoint X)) I).hom.hom) ≫
        eqToHom (congrArg moduleSpecΓFunctor.obj
          (free_obj (Spec (X.presheaf.stalk (genericPoint X))) I)) ≫
        (moduleSpecΓFunctorFreeIso (R := X.functionField) I).hom := by
  unfold genericFiberFreeIso
  simp only [ObjectProperty.ι_obj, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc]
  -- Both sides are the same composite up to unfolding `genericFiber` and `finiteProjectiveEquiv`
  -- on the domain of `Iso.hom`, `Iso.trans`/`mapIso`/`eqToIso` wrappers, and the
  -- (proof-irrelevant) equality proofs inside the `eqToHom` factors.
  rfl

/-- A basis `b` of a `k(X)`-module `M` indexed by a finite type `I` identifies the generic fiber of
the free sheaf `𝒪_X^I` with `M`. -/
def genericFiberFreeIsoOfBasis {M : ModuleCat.{u} X.functionField} {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M) :
    ((genericFiber X).obj (free X I)).obj ≅ M :=
  genericFiberFreeIso X I ≪≫ b.repr.toModuleIso.symm

/-- The forward map of `genericFiberFreeIsoOfBasis b` composes `genericFiberFreeIso X I` with
`b.repr.symm`. -/
theorem genericFiberFreeIsoOfBasis_hom {M : ModuleCat.{u} X.functionField} {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M) :
    (genericFiberFreeIsoOfBasis b).hom =
      (genericFiberFreeIso X I).hom ≫ b.repr.toModuleIso.inv :=
  (rfl)

/-- The inverse map of `genericFiberFreeIsoOfBasis b` composes `b.repr` with
`(genericFiberFreeIso X I).inv`. -/
theorem genericFiberFreeIsoOfBasis_inv {M : ModuleCat.{u} X.functionField} {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M) :
    (genericFiberFreeIsoOfBasis b).inv =
      b.repr.toModuleIso.hom ≫ (genericFiberFreeIso X I).inv :=
  (rfl)

section DominantPullback

variable {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X) [IsDominant g]

private def genericFiberCompιIso (Z : Scheme.{u}) [IsIntegral Z] :
    genericFiber Z ⋙ (finiteProjectiveModules Z.functionField).ι ≅
      (Scheme.Modules.isFiniteLocallyFree Z).ι ⋙
        Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)) ⋙ moduleSpecΓFunctor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullback (Z.fromSpecStalk (genericPoint Z)))
      (ObjectProperty.liftCompιIso (finiteProjectiveModules Z.functionField)
        ((Scheme.Modules.isFiniteLocallyFree (Spec Z.functionField)).ι ⋙ moduleSpecΓFunctor)
        (fun E ↦ finiteProjectiveModules_iff.mpr (finite_projective_moduleSpecΓ E))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso (Z.fromSpecStalk (genericPoint Z)))
      moduleSpecΓFunctor ≪≫
    Functor.associator _ _ _

private lemma genericFiberCompιIso_hom_app (Z : Scheme.{u}) [IsIntegral Z]
    (E : FiniteLocallyFreeSheaf Z) :
    (genericFiberCompιIso Z).hom.app E = eqToHom (genericFiber_obj_obj E) := by
  unfold genericFiberCompιIso genericFiber finiteProjectiveEquiv
  simp [ObjectProperty.liftCompιIso, eqToHom_map]

private lemma genericFiberCompιIso_inv_app (Z : Scheme.{u}) [IsIntegral Z]
    (E : FiniteLocallyFreeSheaf Z) :
    (genericFiberCompιIso Z).inv.app E = eqToHom (genericFiber_obj_obj E).symm := by
  unfold genericFiberCompιIso genericFiber finiteProjectiveEquiv
  simp [ObjectProperty.liftCompιIso, eqToHom_map]

/-- Functor-level comparison between extending scalars of the generic fiber along `g^*` and
taking the generic fiber of `g^* (-)`. -/
def genericFiberPullbackNatIso :
    genericFiber X ⋙ (finiteProjectiveModules X.functionField).ι ⋙
        ModuleCat.extendScalars g.functionFieldMap.hom ≅
      pullback g ⋙ genericFiber Y ⋙ (finiteProjectiveModules Y.functionField).ι :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (genericFiberCompιIso X)
      (ModuleCat.extendScalars g.functionFieldMap.hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
      (Functor.associator _ _ _) ≪≫
    NatIso.ofComponents
      (F := (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
        Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
          (moduleSpecΓFunctor ⋙ ModuleCat.extendScalars g.functionFieldMap.hom))
      (G := (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
        Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
          (Scheme.Modules.pullback (Spec.map g.functionFieldMap) ⋙ moduleSpecΓFunctor))
      (fun E ↦ g.functionFieldMap.moduleSpecΓPullbackIso
        ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj))
      (fun {E F} f ↦ by
        simp only [Functor.comp_map, ObjectProperty.ι_map,
          CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
        exact g.functionFieldMap.moduleSpecΓPullback.naturality
          ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map f.hom)) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
      (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
      (Functor.isoWhiskerRight
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩)
        moduleSpecΓFunctor) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
      (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Functor.isoWhiskerRight (pullbackCompιIso g)
      (Scheme.Modules.pullback (Y.fromSpecStalk (genericPoint Y)) ⋙ moduleSpecΓFunctor)).symm ≪≫
    Functor.associator _ _ _ ≪≫
    (Functor.isoWhiskerLeft (pullback g) (genericFiberCompιIso Y)).symm

/-- Along a dominant morphism `g : Y ⟶ X` of integral schemes, extending scalars of the generic
fiber of `E` along `g^* : k(X) ⟶ k(Y)` yields the generic fiber of `g^* E`. -/
def genericFiberPullbackIso (E : FiniteLocallyFreeSheaf X) :
    (ModuleCat.extendScalars g.functionFieldMap.hom).obj ((genericFiber X).obj E).obj ≅
      ((genericFiber Y).obj ((pullback g).obj E)).obj :=
  (genericFiberPullbackNatIso g).app E

/-- The forward map of `genericFiberPullbackIso g E` is the affine base change of global sections
along `g^*` composed with the pullback square comparison for `Spec k(Y) ⟶ Spec k(X) ⟶ X`. -/
theorem genericFiberPullbackIso_hom (E : FiniteLocallyFreeSheaf X) :
    (genericFiberPullbackIso g E).hom =
      (ModuleCat.extendScalars g.functionFieldMap.hom).map (eqToHom (genericFiber_obj_obj E)) ≫
        (g.functionFieldMap.moduleSpecΓPullback).app
          ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj) ≫
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackCompIsoOfCommSq
            ⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩).hom.app E.obj) ≫
        eqToHom (by simp only [Functor.comp_obj, genericFiber_obj_obj, pullback_obj_obj]) := by
  simp [genericFiberPullbackIso, genericFiberPullbackNatIso, genericFiberCompιIso_hom_app,
    genericFiberCompιIso_inv_app, eqToHom_map]

/-- The generic fiber functor is strong symmetric monoidal, as the composite of pullback and
affine global sections. -/
@[instance_reducible]
def genericFiberBraided (X : Scheme.{u}) [IsIntegral X] : (genericFiber X).Braided :=
  inferInstanceAs ((pullback (X.fromSpecStalk (genericPoint X)) ⋙
    (finiteProjectiveEquiv X.functionField).inverse).Braided)

attribute [instance] genericFiberBraided

/-- The unit comparison on the generic fiber combines the global sections comparison
with the image of the pullback comparison. -/
@[simp]
theorem genericFiber_ε_hom (Z : Scheme.{u}) [IsIntegral Z] :
    (Functor.LaxMonoidal.ε (genericFiber Z)).hom =
      Functor.LaxMonoidal.ε (moduleSpecΓFunctor (R := Z.functionField)) ≫
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackObjUnitIso (Z.fromSpecStalk (genericPoint Z))).inv ≫
            eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
              (MonoidalCategoryStruct.tensorUnit _)).symm) := by
  -- Unfold `genericFiberBraided` to `pullback ⋙ finiteProjectiveEquiv.inverse`.
  change (Functor.LaxMonoidal.ε (finiteProjectiveEquiv Z.functionField).inverse).hom ≫
      ((finiteProjectiveEquiv Z.functionField).inverse.map
        (Functor.LaxMonoidal.ε (pullback (Z.fromSpecStalk (genericPoint Z))))).hom = _
  rw [finiteProjectiveEquiv_inverse_ε_hom, finiteProjectiveEquiv_inverse_map_hom,
    pullback_ε_hom]
  rfl

/-- The tensor comparison on the generic fiber combines the global sections comparison
with the image of the pullback comparison. -/
@[simp]
theorem genericFiber_μ_hom (Z : Scheme.{u}) [IsIntegral Z]
    (E F : FiniteLocallyFreeSheaf Z) :
    (Functor.LaxMonoidal.μ (genericFiber Z) E F).hom =
      Functor.LaxMonoidal.μ (moduleSpecΓFunctor (R := Z.functionField))
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj E).obj
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj F).obj ≫
        moduleSpecΓFunctor.map
          (MonoidalCategoryStruct.tensorHom
              (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) E))
              (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) F)) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)))
              E.obj F.obj ≫
            eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
              (MonoidalCategoryStruct.tensorObj E F)).symm) := by
  -- Unfold `genericFiberBraided` to `pullback ⋙ finiteProjectiveEquiv.inverse`.
  change (Functor.LaxMonoidal.μ (finiteProjectiveEquiv Z.functionField).inverse _ _).hom ≫
      ((finiteProjectiveEquiv Z.functionField).inverse.map
        (Functor.LaxMonoidal.μ (pullback (Z.fromSpecStalk (genericPoint Z))) E F)).hom = _
  rw [finiteProjectiveEquiv_inverse_μ_hom, finiteProjectiveEquiv_inverse_map_hom,
    pullback_μ_hom]
  rfl

open Functor.OplaxMonoidal in
/-- The inverse unit comparison first uses pullback and then global sections. -/
@[simp]
theorem genericFiber_η_hom (Z : Scheme.{u}) [IsIntegral Z] :
    (η (genericFiber Z)).hom =
      moduleSpecΓFunctor.map
        (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
          (MonoidalCategoryStruct.tensorUnit _)) ≫
          (Scheme.Modules.pullbackObjUnitIso (Z.fromSpecStalk (genericPoint Z))).hom) ≫
        (η (finiteProjectiveEquiv Z.functionField).inverse).hom := by
  change ((finiteProjectiveEquiv Z.functionField).inverse.map
      (η (pullback (Z.fromSpecStalk (genericPoint Z))))).hom ≫
    (η (finiteProjectiveEquiv Z.functionField).inverse).hom = _
  rw [finiteProjectiveEquiv_inverse_map_hom, pullback_η_hom]
  rfl

open Functor.OplaxMonoidal MonoidalCategory in
/-- The inverse tensor comparison first uses pullback and then global sections. -/
@[simp]
theorem genericFiber_δ_hom (Z : Scheme.{u}) [IsIntegral Z]
    (E F : FiniteLocallyFreeSheaf Z) :
    (δ (genericFiber Z) E F).hom =
      moduleSpecΓFunctor.map
        (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) (E ⊗ F)) ≫
          δ (Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z))) E.obj F.obj ≫
          (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) E).symm ⊗ₘ
            eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) F).symm)) ≫
        (δ (finiteProjectiveEquiv Z.functionField).inverse
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj E)
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj F)).hom := by
  change ((finiteProjectiveEquiv Z.functionField).inverse.map
      (δ (pullback (Z.fromSpecStalk (genericPoint Z))) E F)).hom ≫
    (δ (finiteProjectiveEquiv Z.functionField).inverse _ _).hom = _
  rw [finiteProjectiveEquiv_inverse_map_hom, pullback_δ_hom]
  rfl

open scoped MonoidalCategory in
private lemma genericFiberCompιIso_hom_unit (Z : Scheme.{u}) [IsIntegral Z] :
    Functor.LaxMonoidal.ε (genericFiber Z ⋙ (finiteProjectiveModules Z.functionField).ι) ≫
        (genericFiberCompιIso Z).hom.app (𝟙_ (FiniteLocallyFreeSheaf Z)) =
      Functor.LaxMonoidal.ε ((Scheme.Modules.isFiniteLocallyFree Z).ι ⋙
        Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)) ⋙
          moduleSpecΓFunctor (R := Z.functionField)) := by
  have h1 : Functor.LaxMonoidal.ε (genericFiber Z ⋙ (finiteProjectiveModules Z.functionField).ι) =
      Functor.LaxMonoidal.ε (moduleSpecΓFunctor (R := Z.functionField)) ≫
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackObjUnitIso (Z.fromSpecStalk (genericPoint Z))).inv ≫
            eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
              (MonoidalCategoryStruct.tensorUnit _)).symm) := by
    simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map,
      Category.id_comp]
    exact genericFiber_ε_hom Z
  refine (congrArg (· ≫ (genericFiberCompιIso Z).hom.app _) h1).trans ?_
  rw [genericFiberCompιIso_hom_app]
  -- Align the codomain across semireducible `genericFiber`/`finiteProjectiveEquiv.inverse`.
  change (Functor.LaxMonoidal.ε (moduleSpecΓFunctor (R := Z.functionField)) ≫
      moduleSpecΓFunctor.map ((Scheme.Modules.pullbackObjUnitIso _).inv ≫
        eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
          (MonoidalCategoryStruct.tensorUnit _)).symm)) ≫
      eqToHom (congrArg moduleSpecΓFunctor.obj
        (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
          (MonoidalCategoryStruct.tensorUnit _))) = _
  simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, Scheme.Modules.pullback_ε,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

open scoped MonoidalCategory in
private lemma genericFiberCompιIso_hom_tensor (Z : Scheme.{u}) [IsIntegral Z]
    (E F : FiniteLocallyFreeSheaf Z) :
    Functor.LaxMonoidal.μ (genericFiber Z ⋙ (finiteProjectiveModules Z.functionField).ι) E F ≫
        (genericFiberCompιIso Z).hom.app (E ⊗ F) =
      ((genericFiberCompιIso Z).hom.app E ⊗ₘ (genericFiberCompιIso Z).hom.app F) ≫
        Functor.LaxMonoidal.μ ((Scheme.Modules.isFiniteLocallyFree Z).ι ⋙
          Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)) ⋙
            moduleSpecΓFunctor (R := Z.functionField)) E F := by
  have h1 : Functor.LaxMonoidal.μ
        (genericFiber Z ⋙ (finiteProjectiveModules Z.functionField).ι) E F =
      Functor.LaxMonoidal.μ (moduleSpecΓFunctor (R := Z.functionField))
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj E).obj
          ((pullback (Z.fromSpecStalk (genericPoint Z))).obj F).obj ≫
        moduleSpecΓFunctor.map
          (MonoidalCategoryStruct.tensorHom
              (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) E))
              (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) F)) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)))
              E.obj F.obj ≫
            eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
              (MonoidalCategoryStruct.tensorObj E F)).symm) := by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_map]
    refine (Category.id_comp _).trans ?_
    exact genericFiber_μ_hom Z E F
  refine (congrArg (· ≫ (genericFiberCompιIso Z).hom.app _) h1).trans ?_
  rw [genericFiberCompιIso_hom_app, genericFiberCompιIso_hom_app, genericFiberCompιIso_hom_app]
  -- Align the codomain across semireducible `genericFiber`/`finiteProjectiveEquiv.inverse`.
  change (Functor.LaxMonoidal.μ (moduleSpecΓFunctor (R := Z.functionField)) _ _ ≫
      moduleSpecΓFunctor.map
        (MonoidalCategoryStruct.tensorHom
            (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) E))
            (eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z)) F)) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z)))
            E.obj F.obj ≫
          eqToHom (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
            (MonoidalCategoryStruct.tensorObj E F)).symm)) ≫
      eqToHom (congrArg moduleSpecΓFunctor.obj
        (pullback_obj_obj (Z.fromSpecStalk (genericPoint Z))
          (MonoidalCategoryStruct.tensorObj E F))) = _
  simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_obj,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, eqToHom_map, eqToHom_map]
  rfl

private instance isMonoidal_genericFiberCompιIso_hom (Z : Scheme.{u}) [IsIntegral Z] :
    NatTrans.IsMonoidal (genericFiberCompιIso Z).hom where
  unit := genericFiberCompιIso_hom_unit Z
  tensor := genericFiberCompιIso_hom_tensor Z

/-- The generic-fiber pullback comparison `genericFiberPullbackNatIso g` is monoidal. -/
instance isMonoidal_genericFiberPullbackNatIso_hom :
    NatTrans.IsMonoidal (genericFiberPullbackNatIso g).hom := by
  let comparison := NatIso.ofComponents
        (F := (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
          Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
            (moduleSpecΓFunctor ⋙ ModuleCat.extendScalars g.functionFieldMap.hom))
        (G := (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
          Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
            (Scheme.Modules.pullback (Spec.map g.functionFieldMap) ⋙ moduleSpecΓFunctor))
        (fun E ↦ g.functionFieldMap.moduleSpecΓPullbackIso
          ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj))
        (fun {E F} f ↦ by
          simp only [Functor.comp_map, ObjectProperty.ι_map,
            CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
          exact g.functionFieldMap.moduleSpecΓPullback.naturality
            ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map f.hom))
  have : NatTrans.IsMonoidal comparison.hom := by
    have heq : comparison.hom =
        Functor.whiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
          (Functor.whiskerLeft (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)))
            g.functionFieldMap.moduleSpecΓPullback) :=
      NatTrans.ext (funext fun _ ↦ CommRingCat.Hom.moduleSpecΓPullbackIso_hom _ _)
    rw [heq]
    infer_instance
  unfold genericFiberPullbackNatIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv]
  -- Expose both monoidality premises before instance search traverses the composite.
  repeat' refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  all_goals infer_instance

/-- The generic-fiber pullback comparison is natural in morphisms of finite locally free
sheaves. -/
@[reassoc]
theorem genericFiberPullbackIso_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (ModuleCat.extendScalars g.functionFieldMap.hom).map ((genericFiber X).map f).hom ≫
        (genericFiberPullbackIso g F).hom =
      (genericFiberPullbackIso g E).hom ≫
        ((genericFiber Y).map ((pullback g).map f)).hom :=
  (genericFiberPullbackNatIso g).hom.naturality f

/-- The `k(Y)`-linear map `(g^* E)_η ⟶ (g^* F)_η` induced by a rational map `f : E_η ⟶ F_η`
via scalar extension along `g^* : k(X) ⟶ k(Y)` and the generic-fiber pullback comparison. -/
def pullbackGenericMap {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    ((genericFiber Y).obj ((pullback g).obj E)).obj ⟶
      ((genericFiber Y).obj ((pullback g).obj F)).obj :=
  (genericFiberPullbackIso g E).inv ≫
    (ModuleCat.extendScalars g.functionFieldMap.hom).map f.hom ≫
      (genericFiberPullbackIso g F).hom

/-- Formula for `pullbackGenericMap` in terms of scalar extension and `genericFiberPullbackIso`. -/
theorem pullbackGenericMap_eq {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    pullbackGenericMap g f =
      (genericFiberPullbackIso g E).inv ≫
        (ModuleCat.extendScalars g.functionFieldMap.hom).map f.hom ≫
          (genericFiberPullbackIso g F).hom :=
  (rfl)

/-- Pulling back the identity map on generic fibers gives the identity. -/
@[simp]
theorem pullbackGenericMap_id (E : FiniteLocallyFreeSheaf X) :
    pullbackGenericMap g (𝟙 ((genericFiber X).obj E)) = 𝟙 _ := by
  simp [pullbackGenericMap]

/-- Pulling back generic-fiber maps respects composition. -/
@[simp, reassoc]
theorem pullbackGenericMap_comp {E F G : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (h : (genericFiber X).obj F ⟶ (genericFiber X).obj G) :
    pullbackGenericMap g (f ≫ h) =
      pullbackGenericMap g f ≫ pullbackGenericMap g h := by
  simp [pullbackGenericMap]

/-- For a regular bundle morphism `φ : E ⟶ F`, the generic-fiber pullback of `φ_η` agrees with
the generic fiber of `g^* φ`. -/
@[simp]
theorem pullbackGenericMap_map {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    pullbackGenericMap g ((genericFiber X).map φ) =
      ((genericFiber Y).map ((pullback g).map φ)).hom := by
  rw [pullbackGenericMap, Iso.inv_comp_eq, genericFiberPullbackIso_naturality]

end DominantPullback

/-- Pulling back sections of a finite locally free sheaf `E` from an affine open `U` containing
the generic point to `Spec k(X)` is injective. -/
theorem pullbackSectionsLE_genericPoint_injective (E : FiniteLocallyFreeSheaf X)
    {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    Function.Injective ((X.fromSpecStalk (genericPoint X)).pullbackSectionsLE
      E.obj U ⊤ (Scheme.fromSpecStalk_preimage_eq_top hη).ge) :=
  have : Module.Projective Γ(X, U) Γ(E.obj, U) :=
    (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U hU).2
  have : Module.Flat Γ(X, U) Γ(E.obj, U) := inferInstance
  (X.fromSpecStalk (genericPoint X)).pullbackSectionsLE_injective_of_flat E.obj hU
    (isAffineOpen_top _) (Scheme.fromSpecStalk_preimage_eq_top hη).ge
    ((X.fromSpecStalk (genericPoint X)).appLE_injective_of_isDominant U ⊤
      (Scheme.fromSpecStalk_preimage_eq_top hη).ge)

/-- The canonical map from sections of a finite locally free sheaf `E` over a nonempty open `U`
into the generic fiber `E_η`, semilinear over `X.germToFunctionField U : Γ(X, U) →+* k(X)`. -/
def sectionsToGenericFiber (E : FiniteLocallyFreeSheaf X) (U : X.Opens) [Nonempty U] :
    Γ(E.obj, U) →ₛₗ[(X.germToFunctionField U).hom] ((genericFiber X).obj E).obj where
  toFun s := (eqToHom (genericFiber_obj_obj E).symm).hom
    (Scheme.Modules.moduleSpecΓAddEquiv
        ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj) |>.symm
      ((X.fromSpecStalk (genericPoint X)).pullbackSectionsLE E.obj U ⊤
        (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge s))
  map_add' x y := by simp
  map_smul' r s := by
    let j := X.fromSpecStalk (genericPoint X)
    have hpre : j ⁻¹ᵁ U = ⊤ := Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)
    have hr : (j.appLE U ⊤ hpre.ge).hom r =
        (Scheme.ΓSpecIso X.functionField).inv ((X.germToFunctionField U).hom r) :=
      ConcreteCategory.congr_hom (X.fromSpecStalk_genericPoint_appLE U) r
    rw [(j.pullbackSectionsLE E.obj U ⊤ hpre.ge).map_smulₛₗ r s, hr,
      Scheme.Modules.moduleSpecΓAddEquiv_symm_smul, map_smul]

/-- Applying `sectionsToGenericFiber` and reading the result in global sections via
`genericFiber_obj_obj` and `moduleSpecΓAddEquiv` recovers `pullbackSectionsLE`. -/
@[simp]
theorem sectionsToGenericFiber_apply (E : FiniteLocallyFreeSheaf X) (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) :
    ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj).moduleSpecΓAddEquiv
        ((eqToHom (genericFiber_obj_obj E)).hom (sectionsToGenericFiber E U s)) =
      (X.fromSpecStalk (genericPoint X)).pullbackSectionsLE E.obj U ⊤
        (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge s := by
  simp [sectionsToGenericFiber, ← ModuleCat.comp_apply]

/-- Restricting a section to a smaller nonempty open preserves its generic value. -/
@[simp]
theorem sectionsToGenericFiber_restrict (E : FiniteLocallyFreeSheaf X) {U V : X.Opens}
    [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(E.obj, U)) :
    sectionsToGenericFiber E V (E.obj.presheaf.map i.op s) = sectionsToGenericFiber E U s := by
  -- Read both generic values as pulled-back sections before comparing them.
  let N := (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj
  have hi : Function.Injective (eqToHom (genericFiber_obj_obj E)).hom :=
    (ConcreteCategory.bijective_of_isIso (eqToHom (genericFiber_obj_obj E))).1
  apply N.moduleSpecΓAddEquiv.injective.comp hi
  dsimp only [N, Function.comp_apply]
  rw [sectionsToGenericFiber_apply, sectionsToGenericFiber_apply]
  exact (X.fromSpecStalk (genericPoint X)).pullbackSectionsLE_map E.obj U ⊤
    (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge i
    (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem V)).ge s

/-- Taking generic values of sections commutes with a morphism of finite locally free sheaves. -/
@[simp]
theorem sectionsToGenericFiber_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F)
    (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)) :
    sectionsToGenericFiber F U (f.hom.app U s) =
      ((genericFiber X).map f).hom (sectionsToGenericFiber E U s) := by
  let j := X.fromSpecStalk (genericPoint X)
  let N := (Scheme.Modules.pullback j).obj E.obj
  have hpre : ⊤ ≤ j ⁻¹ᵁ U := (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge
  have he (v : moduleSpecΓFunctor.obj N) :
      (eqToHom (genericFiber_obj_obj E)).hom ((eqToHom (genericFiber_obj_obj E).symm).hom v) = v :=
    ModuleCat.hom_inv_apply (eqToIso (genericFiber_obj_obj E)) v
  simp only [genericFiber_map_hom, sectionsToGenericFiber, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [he, ← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality,
    j.pullbackSectionsLE_naturality E.obj U ⊤ hpre f.hom s]

/-- Over a nonempty affine open, the generic fiber is the base change of the section module
along the germ map to the function field. -/
theorem isBaseChange_sectionsToGenericFiber (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    letI := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
    haveI : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
      IsScalarTower.of_compHom _ _ _
    IsBaseChange X.functionField
      ({ toFun := sectionsToGenericFiber E U
         map_add' := map_add _
         map_smul' := (sectionsToGenericFiber E U).map_smulₛₗ } :
        Γ(E.obj, U) →ₗ[Γ(X, U)] ((genericFiber X).obj E).obj) := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
  have : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
    IsScalarTower.of_compHom _ _ _
  let j := X.fromSpecStalk (genericPoint X)
  let N := (Scheme.Modules.pullback j).obj E.obj
  have hpre : ⊤ ≤ j ⁻¹ᵁ U := (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge
  let : Algebra Γ(X, U) Γ(Spec X.functionField, ⊤) := (j.appLE U ⊤ hpre).hom.toAlgebra
  let := Module.compHom Γ(N, ⊤) (j.appLE U ⊤ hpre).hom
  have : IsScalarTower Γ(X, U) Γ(Spec X.functionField, ⊤) Γ(N, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let φ : Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(N, ⊤) :=
    { toFun := j.pullbackSectionsLE E.obj U ⊤ hpre
      map_add' := map_add _
      map_smul' := (j.pullbackSectionsLE E.obj U ⊤ hpre).map_smulₛₗ }
  have hφ := j.isBaseChange_pullbackSectionsLE E.obj hU (isAffineOpen_top _) hpre
    (fun _ ↦ rfl) φ (fun _ ↦ rfl)
  let e := (Scheme.ΓSpecIso X.functionField).symm.commRingCatIsoToRingEquiv
  have heΓ (k : X.functionField) : e k = (Scheme.ΓSpecIso X.functionField).inv k :=
    DFunLike.congr_fun (Scheme.ΓSpecIso X.functionField).symm.commRingCatIsoToRingEquiv_toRingHom k
  have he (r : Γ(X, U)) : (j.appLE U ⊤ hpre).hom r = e ((X.germToFunctionField U).hom r) :=
    ConcreteCategory.congr_hom (X.fromSpecStalk_genericPoint_appLE U) r
  let eR : X.functionField ≃ₗ[Γ(X, U)] Γ(Spec X.functionField, ⊤) :=
    e.toAddEquiv.toLinearEquiv fun r k ↦ by
      -- Expose the ring equivalence so that `map_mul` applies.
      change e (r • k) = r • e k
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * e k) (he r).symm
  let i := (eqToIso (genericFiber_obj_obj E).symm).toLinearEquiv
  let eN : Γ(N, ⊤) ≃ₗ[Γ(X, U)] ((genericFiber X).obj E).obj :=
    (N.moduleSpecΓAddEquiv.symm.trans i.toAddEquiv).toLinearEquiv fun r s ↦ by
      -- The scalar actions are pulled back from the two section rings along their germ maps.
      change i (N.moduleSpecΓAddEquiv.symm ((j.appLE U ⊤ hpre).hom r • s)) =
        (X.germToFunctionField U).hom r • i (N.moduleSpecΓAddEquiv.symm s)
      rw [he, heΓ, Scheme.Modules.moduleSpecΓAddEquiv_symm_smul, map_smul]
  -- Transport the affine base change along Γ(Spec k(X), ⊤) ≅ k(X) and the corresponding
  -- identification of the section module with the generic fiber.
  unfold IsBaseChange at hφ ⊢
  convert (hφ.comp_linearEquiv eR).compr₂_linearEquiv eN using 1
  refine LinearMap.ext fun k ↦ LinearMap.ext fun s ↦ ?_
  -- After evaluating the bilinear maps, the transported scalar is `e k`.
  change k • sectionsToGenericFiber E U s =
    i (N.moduleSpecΓAddEquiv.symm (e k • j.pullbackSectionsLE E.obj U ⊤ hpre s))
  rw [heΓ, Scheme.Modules.moduleSpecΓAddEquiv_symm_smul, map_smul]
  rfl

/-- Over a nonempty affine open `U`, the canonical map from `Γ(E, U)` into the generic fiber `E_η`
is injective. -/
theorem sectionsToGenericFiber_injective (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    Function.Injective (sectionsToGenericFiber E U) := by
  intro s t hst
  apply pullbackSectionsLE_genericPoint_injective E hU (Scheme.genericPoint_mem U)
  rw [← sectionsToGenericFiber_apply E U s, ← sectionsToGenericFiber_apply E U t, hst]

/-- Taking the generic fiber is faithful on finite locally free sheaves over an integral
scheme. -/
instance genericFiber_faithful : (genericFiber X).Faithful where
  map_injective {E F} f g hfg := by
    let j := X.fromSpecStalk (genericPoint X)
    have hpb : (pullback j).map f = (pullback j).map g :=
      (finiteProjectiveEquiv X.functionField).inverse.map_injective hfg
    have htop : ((Scheme.Modules.pullback j).map f.hom).app ⊤ =
        ((Scheme.Modules.pullback j).map g.hom).app ⊤ := by
      have h := congrArg (fun α : (pullback j).obj E ⟶ (pullback j).obj F ↦ α.hom) hpb
      rw [pullback_map_hom, pullback_map_hom, cancel_epi, cancel_mono] at h
      exact congrArg (fun α : (Scheme.Modules.pullback j).obj E.obj ⟶
        (Scheme.Modules.pullback j).obj F.obj ↦ α.app ⊤) h
    refine ObjectProperty.hom_ext _ (Scheme.Modules.hom_ext_of_isAffineOpen fun U hU ↦ ?_)
    ext s
    by_cases hη : genericPoint X ∈ U
    · apply pullbackSectionsLE_genericPoint_injective F hU hη
      have hpre := (Scheme.fromSpecStalk_preimage_eq_top hη).ge
      rw [← j.pullbackSectionsLE_naturality E.obj U ⊤ hpre f.hom,
        ← j.pullbackSectionsLE_naturality E.obj U ⊤ hpre g.hom]
      exact ConcreteCategory.congr_hom htop _
    · have _ : Subsingleton Γ(X, U) := Scheme.subsingleton_of_genericPoint_notMem hη
      have _ : Subsingleton Γ(F.obj, U) := Module.subsingleton Γ(X, U) Γ(F.obj, U)
      exact Subsingleton.elim _ _

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
