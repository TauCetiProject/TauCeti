/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Monoidal
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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
generic-fiber morphisms. The map `pullbackGenericSemilinear` sends a generic vector to its
pullback and is semilinear over `g^*`. It commutes with pulling back sections.
Sections on any nonempty open inject into `E_η` (`sectionsToGenericFiber_injective`), so the
generic-fiber functor is faithful (`genericFiber_faithful`). On a nonempty affine open this
map exhibits the generic fiber as the base change
`k(X) ⊗_{Γ(X, U)} Γ(E, U)` (`isBaseChange_sectionsToGenericFiber`), so every generic vector has a
nonzero multiple that is the value of a section over `U` (`exists_sectionsToGenericFiber_eq_smul`).

The functor is additive. `genericFiberBiprodEquiv` identifies the generic fiber of a direct
sum with the product of the generic fibers, and `biprodGenericIso` acts componentwise
in these coordinates.

The generic fiber is exact (`range_genericFiber_map_eq_ker`) and preserves monomorphisms and
epimorphisms of sheaves (`genericFiber_map_injective`, `genericFiber_map_surjective`), since
`Spec k(X) ⟶ X` is flat and global sections of quasi-coherent sheaves on an affine scheme are
exact.

The generic fiber is strong symmetric monoidal by pullback followed by affine global
sections. The comparison for dominant pullback preserves the unit and tensor products.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped ChangeOfRings TensorProduct nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X]

/-- The generic fiber functor on finite locally free sheaves over an integral scheme `X`:
pull back along `Spec k(X) ⟶ X` and take global sections, yielding a finite-dimensional
`k(X)`-vector space. -/
def genericFiber :
    FiniteLocallyFreeSheaf X ⥤ (finiteProjectiveModules X.functionField).FullSubcategory :=
  pullback (X.fromSpecStalk (genericPoint X)) ⋙ (finiteProjectiveEquiv X.functionField).inverse

/-- The factorization of the generic fiber through pullback to the generic point. -/
theorem genericFiber_def :
    genericFiber X = pullback (X.fromSpecStalk (genericPoint X)) ⋙
      (finiteProjectiveEquiv X.functionField).inverse := (rfl)

/-- The generic fiber preserves addition of bundle maps. -/
instance genericFiber_additive : (genericFiber X).Additive := by
  unfold genericFiber
  have := (finiteProjectiveEquiv X.functionField).inverse.additive_of_preserves_binary_products
  infer_instance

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

/-- The generic fiber of a vector bundle of nonzero generic rank is nonzero. -/
theorem nontrivial_genericFiber {E : FiniteLocallyFreeSheaf X} (hE : E.rank (genericPoint X) ≠ 0) :
    Nontrivial ((genericFiber X).obj E).obj :=
  Module.nontrivial_of_finrank_pos (R := X.functionField)
    (by rw [finrank_genericFiber]; exact Nat.pos_of_ne_zero hE)

/-- The generic fiber of a vector bundle of fixed nonzero rank is nonzero. -/
instance {r : ℕ} [NeZero r] (E : FixedRank X r) : Nontrivial ((genericFiber X).obj E.obj).obj :=
  nontrivial_genericFiber (by rw [FixedRank.rank_apply]; exact NeZero.ne r)

/-- A bundle with a one-dimensional generic fiber on an integral scheme is a line bundle. -/
theorem isInvertible_of_genericFiberEquiv
    (E : FiniteLocallyFreeSheaf X)
    (p : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] X.functionField) :
    SheafOfModules.isInvertible X E.obj := by
  apply E.isInvertible_iff_forall_rank_eq_one.mpr
  intro x
  refine (E.rank.isLocallyConstant.apply_eq_of_preconnectedSpace x (genericPoint X)).trans ?_
  exact (finrank_genericFiber E).symm.trans (p.finrank_eq.trans (Module.finrank_self _))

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
      (finiteProjectiveEquivInverseCompιIso Z.functionField) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso (Z.fromSpecStalk (genericPoint Z)))
      moduleSpecΓFunctor ≪≫
    Functor.associator _ _ _

private lemma genericFiberCompιIso_hom_app (Z : Scheme.{u}) [IsIntegral Z]
    (E : FiniteLocallyFreeSheaf Z) :
    (genericFiberCompιIso Z).hom.app E = eqToHom (genericFiber_obj_obj E) := by
  conv_lhs => simp [genericFiberCompιIso, genericFiber, eqToHom_map]
  -- The left associator acts by the identity on the global sections of the pullback.
  exact Category.id_comp _

private lemma genericFiberCompιIso_inv_app (Z : Scheme.{u}) [IsIntegral Z]
    (E : FiniteLocallyFreeSheaf Z) :
    (genericFiberCompιIso Z).inv.app E = eqToHom (genericFiber_obj_obj E).symm := by
  simp only [← NatIso.inv_hom_app, genericFiberCompιIso_hom_app, inv_eqToHom]

private instance isIso_genericFiberBaseChange :
    IsIso (Functor.whiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
      (Functor.whiskerLeft (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)))
        g.functionFieldMap.moduleSpecΓPullback)) := by
  have (E : FiniteLocallyFreeSheaf X) : IsIso ((Functor.whiskerLeft
      (Scheme.Modules.isFiniteLocallyFree X).ι (Functor.whiskerLeft
        (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)))
          g.functionFieldMap.moduleSpecΓPullback)).app E) :=
    g.functionFieldMap.isIso_moduleSpecΓPullback_app
      ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj)
  exact NatIso.isIso_of_isIso_app _

private def genericFiberBaseChangeIso :
    (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
      Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
        (moduleSpecΓFunctor ⋙ ModuleCat.extendScalars g.functionFieldMap.hom) ≅
    (Scheme.Modules.isFiniteLocallyFree X).ι ⋙
      Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)) ⋙
        (Scheme.Modules.pullback (Spec.map g.functionFieldMap) ⋙ moduleSpecΓFunctor) :=
  asIso (Functor.whiskerLeft (Scheme.Modules.isFiniteLocallyFree X).ι
    (Functor.whiskerLeft (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X)))
      g.functionFieldMap.moduleSpecΓPullback))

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
    genericFiberBaseChangeIso g ≪≫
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
  simp [genericFiberPullbackIso, genericFiberPullbackNatIso, genericFiberBaseChangeIso,
    genericFiberCompιIso_hom_app,
    genericFiberCompιIso_inv_app, eqToHom_map]

/-- The generic fiber functor is strong symmetric monoidal, as the composite of pullback and
affine global sections. -/
@[instance_reducible]
def genericFiberBraided (X : Scheme.{u}) [IsIntegral X] : (genericFiber X).Braided :=
  inferInstanceAs ((pullback (X.fromSpecStalk (genericPoint X)) ⋙
    (finiteProjectiveEquiv X.functionField).inverse).Braided)

attribute [instance] genericFiberBraided

private instance isMonoidal_genericFiberCompιIso_hom (Z : Scheme.{u}) [IsIntegral Z] :
    NatTrans.IsMonoidal (genericFiberCompιIso Z).hom := by
  unfold genericFiberCompιIso genericFiber
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  repeat' apply +allowSynthFailures NatTrans.IsMonoidal.comp
  -- Specify the three factors since instance search sees only the composite functors.
  exact inferInstanceAs (NatTrans.IsMonoidal (Functor.associator
    (pullback (Z.fromSpecStalk (genericPoint Z))) (finiteProjectiveEquiv Z.functionField).inverse
    (finiteProjectiveModules Z.functionField).ι).hom)

section Comparisons

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (Z : Scheme.{u}) [IsIntegral Z]

/-- On the underlying modules the unit map is the global sections comparison followed by
the image of the pullback unit. -/
@[simp] theorem genericFiber_ε_hom :
    (ε (genericFiber Z)).hom =
      ε (moduleSpecΓFunctor (R := Z.functionField)) ≫
        moduleSpecΓFunctor.map
          (Scheme.Modules.pullbackObjUnitIso (Z.fromSpecStalk (genericPoint Z))).inv ≫
        eqToHom (genericFiber_obj_obj (𝟙_ (FiniteLocallyFreeSheaf Z))).symm := by
  simpa only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map,
    ObjectProperty.ι_obj, CategoryTheory.Functor.map_id, Category.comp_id,
    genericFiberCompιIso_inv_app, Category.id_comp, Category.assoc, Scheme.Modules.pullback_ε] using
    (NatTrans.IsMonoidal.unit (τ := (genericFiberCompιIso Z).inv)).symm

/-- On underlying modules, the tensor comparison of the generic fiber combines the
global-sections and pullback tensor maps. -/
@[simp] theorem genericFiber_μ_hom (E F : FiniteLocallyFreeSheaf Z) :
    (μ (genericFiber Z) E F).hom =
      (eqToHom (genericFiber_obj_obj E) ⊗ₘ eqToHom (genericFiber_obj_obj F)) ≫
        μ (moduleSpecΓFunctor (R := Z.functionField))
          ((Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z))).obj E.obj)
          ((Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z))).obj F.obj) ≫
        moduleSpecΓFunctor.map
          (μ (Scheme.Modules.pullback (Z.fromSpecStalk (genericPoint Z))) E.obj F.obj) ≫
        eqToHom (genericFiber_obj_obj (E ⊗ F)).symm := by
  let e := genericFiberCompιIso Z
  have h := (e.app (E ⊗ F)).eq_comp_inv.mpr (NatTrans.IsMonoidal.tensor (τ := e.hom) E F)
  dsimp only [e, Iso.app] at h
  simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_map,
    ObjectProperty.ι_obj, CategoryTheory.Functor.map_id, Category.comp_id,
    genericFiberCompιIso_inv_app,
    genericFiberCompιIso_hom_app, Category.assoc] at h
  -- The inclusion preserves tensor products definitionally on underlying objects.
  exact (Category.id_comp _).symm.trans h

end Comparisons

/-- The generic-fiber pullback comparison `genericFiberPullbackNatIso g` is monoidal. -/
instance isMonoidal_genericFiberPullbackNatIso_hom :
    NatTrans.IsMonoidal (genericFiberPullbackNatIso g).hom := by
  have : NatTrans.IsMonoidal (genericFiberBaseChangeIso g).hom := by
    unfold genericFiberBaseChangeIso
    simp only [asIso_hom]
    infer_instance
  unfold genericFiberPullbackNatIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv]
  -- Expose both monoidality premises before instance search traverses the composite.
  repeat' apply +allowSynthFailures NatTrans.IsMonoidal.comp

open MonoidalCategory Functor.LaxMonoidal in
/-- Pullback on generic fibers preserves the unit comparison on the underlying modules. -/
@[reassoc]
theorem genericFiberPullbackIso_unit :
    ε (ModuleCat.extendScalars g.functionFieldMap.hom) ≫
      (ModuleCat.extendScalars g.functionFieldMap.hom).map (ε (genericFiber X)).hom ≫
        (genericFiberPullbackIso g (𝟙_ _)).hom =
      (ε (FiniteLocallyFreeSheaf.pullback g ⋙ genericFiber Y)).hom := by
  have h := NatTrans.IsMonoidal.unit (τ := (genericFiberPullbackNatIso g).hom)
  simp only [comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map,
    Category.assoc, Functor.comp_map] at h
  -- The inclusion has identity unit comparison on underlying modules.
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  simp only [comp_ε, ObjectProperty.FullSubcategory.comp_hom]
  exact h

open MonoidalCategory Functor.LaxMonoidal in
/-- Pullback on generic fibers respects the tensor comparison on the underlying modules. -/
@[reassoc]
theorem genericFiberPullbackIso_tensor (U V : FiniteLocallyFreeSheaf X) :
    μ (ModuleCat.extendScalars g.functionFieldMap.hom)
        ((genericFiber X).obj U).obj ((genericFiber X).obj V).obj ≫
      (ModuleCat.extendScalars g.functionFieldMap.hom).map (μ (genericFiber X) U V).hom ≫
        (genericFiberPullbackIso g (U ⊗ V)).hom =
      ((genericFiberPullbackIso g U).hom ⊗ₘ (genericFiberPullbackIso g V).hom) ≫
        (μ (FiniteLocallyFreeSheaf.pullback g ⋙ genericFiber Y) U V).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := (genericFiberPullbackNatIso g).hom) U V
  simp only [comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_map,
    Category.assoc, Functor.comp_map] at h
  -- The inclusion of finite projectives has identity tensor maps on underlying modules.
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  simp only [comp_μ, ObjectProperty.FullSubcategory.comp_hom]
  exact h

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

/-- Pull back a rational bundle isomorphism along a dominant morphism. -/
def pullbackGenericIso
    {E F : FiniteLocallyFreeSheaf X} (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (genericFiber Y).obj ((pullback g).obj E) ≅ (genericFiber Y).obj ((pullback g).obj F) :=
  (finiteProjectiveModules Y.functionField).isoMk
    ((genericFiberPullbackIso g E).symm ≪≫
      (ModuleCat.extendScalars g.functionFieldMap.hom).mapIso
        ((finiteProjectiveModules X.functionField).ι.mapIso e) ≪≫
      genericFiberPullbackIso g F)

variable {E F H : FiniteLocallyFreeSheaf X}

@[simp] theorem pullbackGenericIso_hom_hom
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (pullbackGenericIso g e).hom.hom = pullbackGenericMap g e.hom := by
  simp [pullbackGenericIso, pullbackGenericMap_eq]

@[simp] theorem pullbackGenericIso_inv_hom
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (pullbackGenericIso g e).inv.hom = pullbackGenericMap g e.inv := by
  simp [pullbackGenericIso, pullbackGenericMap_eq]

@[simp] theorem pullbackGenericIso_refl (E : FiniteLocallyFreeSheaf X) :
    pullbackGenericIso g (Iso.refl ((genericFiber X).obj E)) = Iso.refl _ := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp

@[simp] theorem pullbackGenericIso_trans
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F)
    (d : (genericFiber X).obj F ≅ (genericFiber X).obj H) :
    pullbackGenericIso g (e ≪≫ d) = pullbackGenericIso g e ≪≫ pullbackGenericIso g d := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [pullbackGenericMap_comp]

@[simp] theorem pullbackGenericIso_symm
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    pullbackGenericIso g e.symm = (pullbackGenericIso g e).symm := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp

@[simp] theorem pullbackGenericIso_mapIso (φ : E ≅ F) :
    pullbackGenericIso g ((genericFiber X).mapIso φ) =
      (genericFiber Y).mapIso ((pullback g).mapIso φ) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp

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

section Tensor

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (E F : FiniteLocallyFreeSheaf X)

/-- The tensor comparison on generic fibers takes pure tensors of generic values
to the generic value of the product section. The rule runs before `genericFiber_μ_hom`
expands the comparison. -/
@[simp↓] theorem genericFiber_μ_sectionsToGenericFiber_tmul (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) (t : Γ(F.obj, U)) :
    (μ (genericFiber X) E F).hom.hom
        (E.sectionsToGenericFiber U s ⊗ₜ[X.functionField] F.sectionsToGenericFiber U t) =
      (E ⊗ F).sectionsToGenericFiber U (Scheme.Modules.tmulRight E.obj t s) := by
  rw [genericFiber_μ_hom]
  -- Compare the two sections on the spectrum of the generic stalk.
  let j := X.fromSpecStalk (genericPoint X)
  let N := (Scheme.Modules.pullback j).obj (E ⊗ F).obj
  have he (v : moduleSpecΓFunctor.obj N) :
      (eqToHom (genericFiber_obj_obj (E ⊗ F))).hom
        ((eqToHom (genericFiber_obj_obj (E ⊗ F)).symm).hom v) = v :=
    ModuleCat.hom_inv_apply (eqToIso (genericFiber_obj_obj (E ⊗ F))) v
  have hi : Function.Injective (eqToHom (genericFiber_obj_obj (E ⊗ F))).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, he]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, moduleSpecΓFunctor_μ_tmul]
  apply N.moduleSpecΓAddEquiv.injective
  rw [sectionsToGenericFiber_apply]
  let P := Scheme.Modules.pullback j
  refine Eq.trans (b := (μ P E.obj F.obj).app ⊤
    (Scheme.Modules.tmulRight (P.obj E.obj)
      ((P.obj F.obj).moduleSpecΓAddEquiv
        ((eqToHom (genericFiber_obj_obj F)).hom (F.sectionsToGenericFiber U t)))
      ((P.obj E.obj).moduleSpecΓAddEquiv
        ((eqToHom (genericFiber_obj_obj E)).hom (E.sectionsToGenericFiber U s))))) ?_ ?_
  · refine ((μ P E.obj F.obj).moduleSpecΓAddEquiv_naturality _).trans ?_
    rw [Scheme.Modules.tmulRight_apply]
    erw [Scheme.Modules.moduleSpecΓAddEquiv_apply (P.obj E.obj ⊗ P.obj F.obj),
      Scheme.Modules.moduleSpecΓAddEquiv_apply (P.obj E.obj),
      Scheme.Modules.moduleSpecΓAddEquiv_apply (P.obj F.obj)]
    -- The tensor map on sections is the component of the forgetful tensor map.
    rfl
  rw [sectionsToGenericFiber_apply, sectionsToGenericFiber_apply,
    ← j.δ_app_pullbackSectionsLE_tmulRight]
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app ⊤)
    (Functor.Monoidal.δ_μ P E.obj F.obj)) _

/-- The inverse comparison sends the generic value of a product section to the tensor
of the two generic values. -/
@[simp↓] theorem genericFiber_δ_sectionsToGenericFiber_tmul (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) (t : Γ(F.obj, U)) :
    (δ (genericFiber X) E F).hom.hom
        ((E ⊗ F).sectionsToGenericFiber U (Scheme.Modules.tmulRight E.obj t s)) =
      E.sectionsToGenericFiber U s ⊗ₜ[X.functionField] F.sectionsToGenericFiber U t := by
  rw [← genericFiber_μ_sectionsToGenericFiber_tmul]
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom)
    (Functor.Monoidal.μ_δ (genericFiber X) E F)) _

end Tensor

/-- Over a nonempty affine open, the generic fiber is the base change of the section module
along the germ map to the function field. -/
theorem isBaseChange_sectionsToGenericFiber (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    letI := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
    haveI : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
      IsScalarTower.of_compHom _ _ _
    IsBaseChange X.functionField
      ((sectionsToGenericFiber E U).toLinearMapOfCompHom fun _ _ ↦ rfl) := by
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
  let φ := (j.pullbackSectionsLE E.obj U ⊤ hpre).toLinearMapOfCompHom (fun _ _ ↦ rfl)
  have heval (s : Γ(E.obj, U)) : φ s = j.pullbackSectionsLE E.obj U ⊤ hpre s := by
    unfold φ
    rw [LinearMap.coe_toLinearMapOfCompHom]
  have hφ := j.isBaseChange_pullbackSectionsLE_appLE E.obj hU (isAffineOpen_top _) hpre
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
  change k • (sectionsToGenericFiber E U).toLinearMapOfCompHom (fun _ _ ↦ rfl) s =
    i (N.moduleSpecΓAddEquiv.symm (e k • φ s))
  rw [LinearMap.coe_toLinearMapOfCompHom, heval, heΓ,
    Scheme.Modules.moduleSpecΓAddEquiv_symm_smul, map_smul]
  rfl

/-- Over a nonempty affine open `U`, the canonical map from `Γ(E, U)` into the generic fiber `E_η`
is injective. -/
private theorem sectionsToGenericFiber_injective_of_isAffineOpen (E : FiniteLocallyFreeSheaf X)
    (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    Function.Injective (sectionsToGenericFiber E U) := by
  intro s t hst
  apply pullbackSectionsLE_genericPoint_injective E hU (Scheme.genericPoint_mem U)
  rw [← sectionsToGenericFiber_apply E U s, ← sectionsToGenericFiber_apply E U t, hst]

/-- Sections of a finite locally free sheaf over any nonempty open inject into the generic fiber. -/
theorem sectionsToGenericFiber_injective (E : FiniteLocallyFreeSheaf X)
    (U : X.Opens) [Nonempty U] : Function.Injective (sectionsToGenericFiber E U) := by
  intro s t hst
  refine TopCat.Presheaf.IsSheaf.section_ext E.obj.isSheaf fun x hx ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, hVU, hxV, sectionsToGenericFiber_injective_of_isAffineOpen E V hV ?_⟩
  rw [sectionsToGenericFiber_restrict E (homOfLE hVU),
    sectionsToGenericFiber_restrict E (homOfLE hVU), hst]

/-- Sections agree when they agree at the generic point whenever the open is nonempty. -/
lemma section_ext_of_genericFiber (F : FiniteLocallyFreeSheaf X) (U : X.Opens)
    {s t : Γ(F.obj, U)}
    (h : ∀ _ : Nonempty U, sectionsToGenericFiber F U s = sectionsToGenericFiber F U t) :
    s = t := by
  rcases isEmpty_or_nonempty U with hU | hU
  · exact Scheme.Modules.section_ext_of_isEmpty _ _
  exact sectionsToGenericFiber_injective F U (h hU)

/-- Maps of restrictions agree if they induce the same generic values on all local sections. -/
theorem overHom_ext_of_genericFiber (M : X.Modules) (F : FiniteLocallyFreeSheaf X) {U : X.Opens}
    {φ ψ : M.over U ⟶ F.obj.over U}
    (h : ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U) (m : Γ(M, V)),
      F.sectionsToGenericFiber V (φ.val.app (op (Over.mk i)) m) =
        F.sectionsToGenericFiber V (ψ.val.app (op (Over.mk i)) m)) : φ = ψ := by
  ext V m
  -- V is the opposite of the object Over.mk V.unop.hom.
  exact F.section_ext_of_genericFiber V.unop.left fun _ ↦ h _ V.unop.hom m

/-- The images of sections over a nonempty affine open span the generic fiber. -/
theorem span_range_sectionsToGenericFiber_eq_top (E : FiniteLocallyFreeSheaf X)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    Submodule.span X.functionField (Set.range (sectionsToGenericFiber E U)) = ⊤ := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
  have : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
    IsScalarTower.of_compHom _ _ _
  simpa only [LinearMap.coe_toLinearMapOfCompHom] using
    (isBaseChange_sectionsToGenericFiber E U hU).span_range_eq_top

/-- The `g^*`-semilinear map `E_η → (g^* E)_η` induced by a dominant morphism `g : Y ⟶ X`. -/
def pullbackGenericSemilinear {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X) [IsDominant g]
    (E : FiniteLocallyFreeSheaf X) :
    ((genericFiber X).obj E).obj →ₛₗ[g.functionFieldMap.hom]
      ((genericFiber Y).obj ((pullback g).obj E)).obj :=
  ModuleCat.extendScalarsHomEquivSemilinearMap g.functionFieldMap.hom _ _
    (genericFiberPullbackIso g E).hom

/-- `pullbackGenericSemilinear g E` acts via `genericFiberPullbackIso g E` on `1 ⊗ v`. -/
theorem pullbackGenericSemilinear_apply {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) (v : ((genericFiber X).obj E).obj) :
    pullbackGenericSemilinear g E v = (genericFiberPullbackIso g E).hom
      ((1 : Y.functionField) ⊗ₜ[X.functionField, g.functionFieldMap.hom] v) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_apply _ _ _

/-- Pulling a generic vector back along a dominant morphism is injective. -/
theorem pullbackGenericSemilinear_injective {Y : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ X) [IsDominant g]
    (E : FiniteLocallyFreeSheaf X) : Function.Injective (pullbackGenericSemilinear g E) := by
  let : Algebra X.functionField Y.functionField := g.functionFieldMap.hom.toAlgebra
  have hi : Function.Injective (genericFiberPullbackIso g E).hom :=
    (ConcreteCategory.bijective_of_isIso (genericFiberPullbackIso g E).hom).1
  intro v w h
  rw [pullbackGenericSemilinear_apply, pullbackGenericSemilinear_apply] at h
  apply ModuleCat.ExtendScalars.oneTmul_injective (S := Y.functionField)
    ((genericFiber X).obj E).obj
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  exact hi h

/-- Pullback of a generic map commutes with pulling back vectors. -/
@[simp] theorem pullbackGenericMap_apply_semilinear {Y : Scheme.{u}} [IsIntegral Y]
    (e : Y ⟶ X) [IsDominant e]
    {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (v : ((genericFiber X).obj E).obj) :
    pullbackGenericMap e g (pullbackGenericSemilinear e E v) =
      pullbackGenericSemilinear e F (g.hom v) := by
  rw [pullbackGenericSemilinear_apply, pullbackGenericSemilinear_apply, pullbackGenericMap_eq]
  simp only [ConcreteCategory.comp_apply]
  refine congrArg (genericFiberPullbackIso e F).hom ?_
  exact (congrArg ((ModuleCat.extendScalars e.functionFieldMap.hom).map g.hom)
    (Iso.hom_inv_id_apply (genericFiberPullbackIso e E) _)).trans
      (ModuleCat.ExtendScalars.map_tmul e.functionFieldMap.hom g.hom 1 v)

/-- Compute the generic pullback of a section by first pulling it to the generic point.
This isolates the two transports of sheaves in the comparison isomorphism. -/
private theorem genericFiberPullbackIso_one_tmul_section {Y : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ X) [IsDominant g] (E : FiniteLocallyFreeSheaf X)
    (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)) :
    let jX := X.fromSpecStalk (genericPoint X)
    let jY := Y.fromSpecStalk (genericPoint Y)
    let φ := Spec.map g.functionFieldMap
    let N := (Scheme.Modules.pullback jX).obj E.obj
    let M : (Spec Y.functionField).Modules :=
      (Scheme.Modules.pullback jY).obj ((pullback g).obj E).obj
    let sq := Scheme.Modules.pullbackCompIsoOfCommSq
      (⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩ : CommSq φ jY jX g)
    let hpreU := (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge
    M.moduleSpecΓAddEquiv ((eqToHom (genericFiber_obj_obj ((pullback g).obj E))).hom
      (pullbackGenericSemilinear g E (sectionsToGenericFiber E U s))) =
      ((Scheme.Modules.pullback jY).map (eqToHom (pullback_obj_obj g E).symm)).app ⊤
        ((sq.hom.app E.obj).app ⊤ (φ.pullbackSectionsLE N ⊤ ⊤ (by simp)
          (jX.pullbackSectionsLE E.obj U ⊤ hpreU s))) := by
  intro jX jY φ N M sq hpreU
  rw [pullbackGenericSemilinear_apply, genericFiberPullbackIso_hom]
  have hcomp_eq : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback jY).obj
      ((Scheme.Modules.pullback g).obj E.obj)) = moduleSpecΓFunctor.obj M :=
    congrArg (moduleSpecΓFunctor.obj <| (Scheme.Modules.pullback jY).obj ·)
      (pullback_obj_obj g E).symm
  -- Combine the two transports at the target into the equality used above.
  have hassoc :
      ((ModuleCat.extendScalars g.functionFieldMap.hom).map (eqToHom (genericFiber_obj_obj E)) ≫
        g.functionFieldMap.moduleSpecΓPullback.app N ≫ moduleSpecΓFunctor.map (sq.hom.app E.obj) ≫
        eqToHom (hcomp_eq.trans (genericFiber_obj_obj ((pullback g).obj E)).symm)) ≫
      eqToHom (genericFiber_obj_obj ((pullback g).obj E)) =
      (ModuleCat.extendScalars g.functionFieldMap.hom).map (eqToHom (genericFiber_obj_obj E)) ≫
        g.functionFieldMap.moduleSpecΓPullback.app N ≫ moduleSpecΓFunctor.map (sq.hom.app E.obj) ≫
        eqToHom hcomp_eq := by simp only [Category.assoc, eqToHom_trans]
  have hstep1 := (ModuleCat.ExtendScalars.map_tmul g.functionFieldMap.hom
    (eqToHom (genericFiber_obj_obj E)) (1 : Y.functionField) _).trans
      (congrArg _ (N.moduleSpecΓAddEquiv.eq_symm_apply.mpr (sectionsToGenericFiber_apply E U s)))
  -- Combine the target transports, then move them through evaluation on global sections.
  refine (congrArg M.moduleSpecΓAddEquiv (ConcreteCategory.congr_hom hassoc _)).trans ?_
  rw [← eqToHom_map]
  refine ((eqToHom (congrArg (Scheme.Modules.pullback jY).obj
    (pullback_obj_obj g E).symm)).moduleSpecΓAddEquiv_naturality _).trans ?_
  rw [← eqToHom_map]
  refine congrArg _ ?_
  -- Naturality reduces the comparison square to the image of the pure tensor.
  refine ((sq.hom.app E.obj).moduleSpecΓAddEquiv_naturality _).trans (congrArg _ ?_)
  refine (congrArg _ (congrArg _ hstep1)).trans ?_
  exact g.functionFieldMap.moduleSpecΓPullback_app_one_tmul_eq_pullbackSectionsLE N _

/-- Pulling back a section over `U` to `V ≤ g ⁻¹ᵁ U` commutes with `pullbackGenericSemilinear`. -/
theorem sectionsToGenericFiber_pullbackSectionsLE {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) {U : X.Opens} [Nonempty U] {V : Y.Opens}
    [Nonempty V] (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(E.obj, U)) :
    sectionsToGenericFiber ((pullback g).obj E) V
        ((eqToHom (pullback_obj_obj g E).symm).app V (g.pullbackSectionsLE E.obj U V hVU s)) =
      pullbackGenericSemilinear g E (sectionsToGenericFiber E U s) := by
  let jX := X.fromSpecStalk (genericPoint X); let jY := Y.fromSpecStalk (genericPoint Y)
  let φ := Spec.map g.functionFieldMap
  let M : (Spec Y.functionField).Modules :=
    (Scheme.Modules.pullback jY).obj ((pullback g).obj E).obj
  have hpreU : ⊤ ≤ jX ⁻¹ᵁ U := (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge
  apply M.moduleSpecΓAddEquiv.injective.comp
    (ConcreteCategory.bijective_of_isIso (eqToHom (genericFiber_obj_obj _))).1
  dsimp only [Function.comp_apply]
  -- Compare the two sections in the common module over the generic point.
  rw [sectionsToGenericFiber_apply, genericFiberPullbackIso_one_tmul_section]
  -- The remaining square commutes by composition and naturality of pullback sections.
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
    (⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩ : CommSq φ jY jX g) E.obj U ⊤ hpreU V hVU ⊤
    (by simp) (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem V)).ge]
  rw [← Scheme.Hom.pullbackSectionsLE_naturality]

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

/-- **Clearing denominators in the generic fiber.** Over a nonempty affine open `U`, a vector in the
`k(X)`-span of the generic values of a submodule `N` of `Γ(E, U)` becomes the generic value of an
element of `N` after multiplication by some nonzero function on `U`. -/
theorem exists_sectionsToGenericFiber_eq_smul_of_mem_span (E : FiniteLocallyFreeSheaf X)
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (N : Submodule Γ(X, U) Γ(E.obj, U))
    {v : ((genericFiber X).obj E).obj}
    (hv : v ∈ Submodule.span X.functionField (sectionsToGenericFiber E U '' N)) :
    ∃ a : Γ(X, U), a ≠ 0 ∧ ∃ s ∈ N,
      sectionsToGenericFiber E U s = (X.germToFunctionField U).hom a • v := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
  have : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
    IsScalarTower.of_compHom _ _ _
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  -- Functions on `U` act on the generic fiber through the germ map, by definition of the action.
  have hsmul (a : Γ(X, U)) (w : ((genericFiber X).obj E).obj) :
      a • w = (X.germToFunctionField U).hom a • w := rfl
  obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span Γ(X, U)⁰ X.functionField _ v hv
  rw [← LinearMap.coe_toLinearMapOfCompHom (sectionsToGenericFiber E U) hsmul,
    ← Submodule.map_span, Submodule.span_eq, Submodule.mem_map] at ha
  obtain ⟨s, hs, hsa⟩ := ha
  rw [LinearMap.coe_toLinearMapOfCompHom, Submonoid.smul_def, hsmul] at hsa
  exact ⟨a, nonZeroDivisors.coe_ne_zero a, s, hs, hsa⟩

/-- Over a nonempty affine open `U`, some nonzero multiple of every vector in the generic fiber of
`E` is the generic value of a section of `E` over `U`. -/
theorem exists_sectionsToGenericFiber_eq_smul (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    [Nonempty U] (hU : IsAffineOpen U) (v : ((genericFiber X).obj E).obj) :
    ∃ c : X.functionField, c ≠ 0 ∧ ∃ s : Γ(E.obj, U), sectionsToGenericFiber E U s = c • v := by
  obtain ⟨a, ha, s, -, hs⟩ :=
    exists_sectionsToGenericFiber_eq_smul_of_mem_span E hU ⊤ (v := v) (by
      rw [Submodule.top_coe, Set.image_univ, span_range_sectionsToGenericFiber_eq_top E U hU]
      exact Submodule.mem_top)
  exact ⟨_, (map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr ha, s, hs⟩

/-- **The generic fiber is exact.** If `E ⟶ F ⟶ G` is an exact sequence of finite locally free
sheaves, then the image of `E_η` in `F_η` is the kernel of `F_η ⟶ G_η`. -/
theorem range_genericFiber_map_eq_ker {E F G : FiniteLocallyFreeSheaf X} (f : E ⟶ F) (g : F ⟶ G)
    {w : f.hom ≫ g.hom = 0} (h : (ShortComplex.mk f.hom g.hom w).Exact) :
    LinearMap.range ((genericFiber X).map f).hom.hom =
      LinearMap.ker ((genericFiber X).map g).hom.hom := by
  let P := Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))
  let S := (ShortComplex.mk f.hom g.hom w).map P
  have : S.X₁.IsQuasicoherent := inferInstanceAs (P.obj E.obj).IsQuasicoherent
  have : S.X₂.IsQuasicoherent := inferInstanceAs (P.obj F.obj).IsQuasicoherent
  have hw : ((genericFiber X).map f).hom ≫ ((genericFiber X).map g).hom = 0 := by
    simp only [genericFiber_map_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← Functor.map_comp_assoc, ← Functor.map_comp, w, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  have hS : (ShortComplex.mk _ _ hw).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (eqToIso (genericFiber_obj_obj E))
      (eqToIso (genericFiber_obj_obj F)) (eqToIso (genericFiber_obj_obj G))
      (by simp [P]) (by simp [P]))).mpr
        (exact_map_moduleSpecΓFunctor_of_isQuasicoherent (h.map P))
  exact hS.moduleCat_range_eq_ker

/-- The generic fiber sends a monomorphism of sheaves to an injective map. -/
theorem genericFiber_map_injective {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom] :
    Function.Injective ((genericFiber X).map f).hom := by
  rw [← ModuleCat.mono_iff_injective, genericFiber_map_hom]
  infer_instance

/-- A map of bundles is a monomorphism of sheaves exactly when it is injective on the
generic fiber. This works because sections on nonempty opens embed in that fiber. -/
theorem genericFiber_map_injective_iff {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    Function.Injective ((genericFiber X).map φ).hom ↔ Mono φ.hom := by
  refine ⟨fun hφ ↦ ?_, fun _ ↦ genericFiber_map_injective φ⟩
  constructor
  intro Z u v huv
  ext U s
  apply E.section_ext_of_genericFiber U
  intro _
  apply hφ
  rw [← sectionsToGenericFiber_naturality, ← sectionsToGenericFiber_naturality]
  exact congrArg (fun t : Z ⟶ F.obj ↦ F.sectionsToGenericFiber U (t.app U s)) huv

/-- The generic fiber sends a monomorphism between vector bundles of the same generic rank to a
bijective map. -/
theorem genericFiber_map_bijective {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Mono f.hom]
    (h : E.rank (genericPoint X) = F.rank (genericPoint X)) :
    Function.Bijective ((genericFiber X).map f).hom.hom :=
  ⟨genericFiber_map_injective f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_genericFiber, finrank_genericFiber, h])).mp (genericFiber_map_injective f)⟩

/-- The generic fiber sends an epimorphism of sheaves to a surjective map. -/
theorem genericFiber_map_surjective {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) [Epi f.hom] :
    Function.Surjective ((genericFiber X).map f).hom := by
  have : Epi (moduleSpecΓFunctor.map
      ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map f.hom)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  rw [← ModuleCat.epi_iff_surjective, genericFiber_map_hom]
  infer_instance

section Biprod

open CategoryTheory.Limits

variable (E F : FiniteLocallyFreeSheaf X)

attribute [local instance] preservesBinaryBiproduct_of_preservesBinaryCoproduct

/-- Identify the generic fiber of a direct sum with the product of generic fibers. -/
def genericFiberBiprodEquiv :
    ((genericFiber X).obj (E ⊞ F)).obj ≃ₗ[X.functionField]
      ((genericFiber X).obj E).obj × ((genericFiber X).obj F).obj :=
  (genericFiber X ⋙ (finiteProjectiveModules _).ι).mapBiprodLinearEquiv E F

/-- The comparison is given by the generic fibers of the two projections. -/
theorem genericFiberBiprodEquiv_apply (v : ((genericFiber X).obj (E ⊞ F)).obj) :
    genericFiberBiprodEquiv E F v =
      (((genericFiber X).map biprod.fst).hom v, ((genericFiber X).map biprod.snd).hom v) :=
  (genericFiber X ⋙ (finiteProjectiveModules _).ι).mapBiprodLinearEquiv_apply E F v

/-- The inverse adds the images of both inclusions. -/
theorem genericFiberBiprodEquiv_symm_apply
    (p : ((genericFiber X).obj E).obj × ((genericFiber X).obj F).obj) :
    (genericFiberBiprodEquiv E F).symm p =
      ((genericFiber X).map biprod.inl).hom p.1 + ((genericFiber X).map biprod.inr).hom p.2 :=
  (genericFiber X ⋙ (finiteProjectiveModules _).ι).mapBiprodLinearEquiv_symm_apply E F p

/-- The first inclusion has zero second coordinate on generic fibers. -/
@[simp↓] theorem genericFiberBiprodEquiv_map_inl (v : ((genericFiber X).obj E).obj) :
    genericFiberBiprodEquiv E F (((genericFiber X).map biprod.inl).hom v) = (v, 0) := by
  apply (genericFiberBiprodEquiv E F).symm.injective
  rw [LinearEquiv.symm_apply_apply, genericFiberBiprodEquiv_symm_apply, map_zero, add_zero]

/-- The second inclusion has zero first coordinate on generic fibers. -/
@[simp↓] theorem genericFiberBiprodEquiv_map_inr (v : ((genericFiber X).obj F).obj) :
    genericFiberBiprodEquiv E F (((genericFiber X).map biprod.inr).hom v) = (0, v) := by
  apply (genericFiberBiprodEquiv E F).symm.injective
  rw [LinearEquiv.symm_apply_apply, genericFiberBiprodEquiv_symm_apply, map_zero, zero_add]

variable {E F} {E' F' : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj E')
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj F')

/-- The direct sum of two generic isomorphisms between vector bundles. -/
abbrev biprodGenericIso :
    (genericFiber X).obj (E ⊞ F) ≅ (genericFiber X).obj (E' ⊞ F') :=
  Functor.mapBiprodIso g h

/-- In product coordinates the direct sum acts componentwise. -/
@[simp] theorem genericFiberBiprodEquiv_biprodGenericIso_hom
    (v : ((genericFiber X).obj (E ⊞ F)).obj) :
    genericFiberBiprodEquiv E' F' ((biprodGenericIso g h).hom.hom v) =
      (g.hom.hom ((genericFiberBiprodEquiv E F v).1),
        h.hom.hom ((genericFiberBiprodEquiv E F v).2)) := by
  rw [genericFiberBiprodEquiv_apply, genericFiberBiprodEquiv_apply]
  -- Evaluate the two identities of morphisms on the underlying module.
  exact Prod.ext (congrArg (fun k ↦ k.hom v) (Functor.mapBiprodIso_hom_map_fst g h))
    (congrArg (fun k ↦ k.hom v) (Functor.mapBiprodIso_hom_map_snd g h))

@[simp] theorem genericFiberBiprodEquiv_biprodGenericIso_inv
    (v : ((genericFiber X).obj (E' ⊞ F')).obj) :
    genericFiberBiprodEquiv E F ((biprodGenericIso g h).inv.hom v) =
      (g.inv.hom ((genericFiberBiprodEquiv E' F' v).1),
        h.inv.hom ((genericFiberBiprodEquiv E' F' v).2)) := by
  rw [← Iso.symm_hom, Functor.mapBiprodIso_symm, genericFiberBiprodEquiv_biprodGenericIso_hom,
    Iso.symm_hom, Iso.symm_hom]

end Biprod

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
