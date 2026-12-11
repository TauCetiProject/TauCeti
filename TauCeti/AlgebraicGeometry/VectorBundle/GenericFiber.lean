/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import Mathlib.RingTheory.Flat.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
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
of `g^* E`, naturally in `E`. Finally, the generic-fiber functor is faithful: on every nonempty
affine open `U` of `X`, the sections `Γ(E, U)` are projective over `Γ(X, U)` and therefore inject
into their base change `k(X) ⊗_{Γ(X, U)} Γ(E, U) ≅ E_η`.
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
def genericFiber :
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
  have h := rank_pullback_apply j E x
  rw [Scheme.fromSpecStalk_closedPoint] at h
  let M := (genericFiber X).obj E
  have hrank := rank_finiteProjectiveEquiv_functor_obj_apply (R := X.functionField) M x
  have hcounit := congrFun (congrArg DFunLike.coe (rank_eq_of_iso
    ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
      ((finiteProjectiveEquiv X.functionField).counitIso.app ((pullback j).obj E))))) x
  dsimp only [Functor.comp_obj, Functor.id_obj] at hcounit
  -- By definition, `(genericFiber X).obj E` is the inverse of `finiteProjectiveEquiv` applied to
  -- the pullback of `E` along `j`.
  rw [show (finiteProjectiveEquiv X.functionField).inverse.obj ((pullback j).obj E) = M from rfl]
    at hcounit
  have _ : Module.Free X.functionField M.obj := inferInstance
  rw [← h, ← hcounit, hrank, Module.rankAtStalk_eq_finrank_of_free]
  -- The right side evaluates the constant function `finrank` at the point `x`, whose type
  -- `Spec k(X)` is by definition `PrimeSpectrum k(X)`; `M` is the `let`-bound generic fiber.
  rfl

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

/-- A basis `b` of a `k(X)`-module `M` indexed by a finite type `I` identifies the generic fiber of
the free sheaf `𝒪_X^I` with `M`. -/
def genericFiberFreeIsoOfBasis {M : ModuleCat.{u} X.functionField} {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M) :
    ((genericFiber X).obj (free X I)).obj ≅ M :=
  genericFiberFreeIso X I ≪≫ b.repr.toModuleIso.symm

section DominantPullback

variable {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X) [IsDominant g]

/-- Along a dominant morphism `g : Y ⟶ X` of integral schemes, extending scalars of the generic
fiber of `E` along `g^* : k(X) ⟶ k(Y)` yields the generic fiber of `g^* E`. -/
def genericFiberPullbackIso (E : FiniteLocallyFreeSheaf X) :
    (ModuleCat.extendScalars g.functionFieldMap.hom).obj ((genericFiber X).obj E).obj ≅
      ((genericFiber Y).obj ((pullback g).obj E)).obj :=
  (ModuleCat.extendScalars g.functionFieldMap.hom).mapIso (eqToIso (genericFiber_obj_obj E)) ≪≫
    g.functionFieldMap.moduleSpecΓPullbackIso
      ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).obj E.obj) ≪≫
    moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.pullbackCompIsoOfCommSq
        ⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩).app E.obj) ≪≫
    eqToIso (by simp only [Functor.comp_obj, genericFiber_obj_obj, pullback_obj_obj])

/-- The generic-fiber pullback comparison is natural in morphisms of finite locally free
sheaves. -/
@[reassoc]
theorem genericFiberPullbackIso_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (ModuleCat.extendScalars g.functionFieldMap.hom).map ((genericFiber X).map f).hom ≫
        (genericFiberPullbackIso g F).hom =
      (genericFiberPullbackIso g E).hom ≫
        ((genericFiber Y).map ((pullback g).map f)).hom := by
  -- The comparison is a composite of two natural isomorphisms (up to `eqToHom` coherences), so
  -- the square is pasted from two naturality squares: `hΓ` for the base change of global sections
  -- along `k(X) ⟶ k(Y)`, and `hsq` for the pullback comparison along the commutative square
  -- `Spec k(Y) ⟶ Spec k(X) ⟶ X = Spec k(Y) ⟶ Y ⟶ X`.
  have hΓ := (g.functionFieldMap.moduleSpecΓPullback).naturality
    ((Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map f.hom)
  dsimp only [Functor.comp_map] at hΓ
  have hsq := (Scheme.Modules.pullbackCompIsoOfCommSq
    ⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩).hom.naturality f.hom
  dsimp only [Functor.comp_map] at hsq
  dsimp only [genericFiberPullbackIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, CommRingCat.Hom.moduleSpecΓPullbackIso_hom,
    genericFiber_map_hom, genericFiber_map_hom, pullback_map_hom]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  -- Cancel the leading `eqToHom` coherence, then slide `f` across the first square `hΓ`.
  congr 1
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    reassoc_of% hΓ]
  -- Cancel the base-change factor, then slide `f` across the second square `hsq`.
  congr 1
  rw [← moduleSpecΓFunctor.map_comp_assoc]
  simp only [Iso.app_hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsq, moduleSpecΓFunctor.map_comp_assoc]
  simp

end DominantPullback

private theorem pullbackSectionsLE_injective_of_isAffineOpen (E : FiniteLocallyFreeSheaf X)
    {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    Function.Injective ((X.fromSpecStalk (genericPoint X)).pullbackSectionsLE
      E.obj U ⊤ (Scheme.fromSpecStalk_preimage_eq_top hη).ge) := by
  let j := X.fromSpecStalk (genericPoint X)
  have hpre : j ⁻¹ᵁ U = ⊤ := Scheme.fromSpecStalk_preimage_eq_top hη
  let _hAlg : Algebra Γ(X, U) Γ(Spec X.functionField, ⊤) :=
    (j.appLE U ⊤ hpre.ge).hom.toAlgebra
  let _hMod : Module Γ(X, U) Γ((Scheme.Modules.pullback j).obj E.obj, ⊤) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Spec X.functionField, ⊤))
  have _hTower : IsScalarTower Γ(X, U) Γ(Spec X.functionField, ⊤)
      Γ((Scheme.Modules.pullback j).obj E.obj, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  have _hProj : Module.Projective Γ(X, U) Γ(E.obj, U) :=
    (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U hU).2
  have _hFlat : Module.Flat Γ(X, U) Γ(E.obj, U) := inferInstance
  have hinj : Function.Injective (algebraMap Γ(X, U) Γ(Spec X.functionField, ⊤)) := by
    let ι := (Spec (X.presheaf.stalk (genericPoint X))).presheaf.map
      (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op
    let _ : Algebra Γ(X, U) Γ(Spec X.functionField, j ⁻¹ᵁ U) := (j.app U).hom.toAlgebra
    have hfrac := Scheme.isFractionRing_app_fromSpecStalk_genericPoint (X := X) hU
    have hcomp : algebraMap Γ(X, U) Γ(Spec X.functionField, j ⁻¹ᵁ U) =
        ι.hom.comp (algebraMap Γ(X, U) Γ(Spec X.functionField, ⊤)) := by
      ext r
      simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE, ι, RingHom.comp_apply,
        ← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp,
        homOfLE_refl, op_id]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact Function.Injective.of_comp (f := ι.hom) <| by
      simpa [hcomp, RingHom.coe_comp] using
        IsFractionRing.injective Γ(X, U) Γ(Spec X.functionField, j ⁻¹ᵁ U)
  have _hFaith : FaithfulSMul Γ(X, U) Γ(Spec X.functionField, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let φ : Γ(E.obj, U) →ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback j).obj E.obj, ⊤) :=
    { toFun := j.pullbackSectionsLE E.obj U ⊤ hpre.ge
      map_add' := map_add _
      map_smul' r s := (j.pullbackSectionsLE E.obj U ⊤ hpre.ge).map_smulₛₗ r s }
  have hbc : IsBaseChange Γ(Spec X.functionField, ⊤) φ :=
    j.isBaseChange_pullbackSectionsLE E.obj hU (isAffineOpen_top _) hpre.ge
      (fun _ ↦ rfl) φ (fun _ ↦ rfl)
  exact IsBaseChange.injective_of_tensorProduct_mk_injective hbc
    (Module.Flat.tensorProduct_mk_injective Γ(X, U) Γ(E.obj, U)
      Γ(Spec X.functionField, ⊤))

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
    refine ObjectProperty.hom_ext _ (Scheme.Modules.hom_ext _ _ fun V ↦ ?_)
    ext s
    refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
    have hf : F.obj.presheaf.map (homOfLE hUV).op (f.hom.app V s) =
        f.hom.app U (E.obj.presheaf.map (homOfLE hUV).op s) :=
      (ConcreteCategory.congr_hom (f.hom.mapPresheaf.naturality (homOfLE hUV).op) s).symm
    have hg : F.obj.presheaf.map (homOfLE hUV).op (g.hom.app V s) =
        g.hom.app U (E.obj.presheaf.map (homOfLE hUV).op s) :=
      (ConcreteCategory.congr_hom (g.hom.mapPresheaf.naturality (homOfLE hUV).op) s).symm
    rw [hf, hg]
    by_cases hη : genericPoint X ∈ U
    · apply pullbackSectionsLE_injective_of_isAffineOpen F hU hη
      have hpre := (Scheme.fromSpecStalk_preimage_eq_top hη).ge
      rw [← j.pullbackSectionsLE_naturality E.obj U ⊤ hpre f.hom,
        ← j.pullbackSectionsLE_naturality E.obj U ⊤ hpre g.hom]
      exact ConcreteCategory.congr_hom htop _
    · have _ : Subsingleton Γ(X, U) := Scheme.subsingleton_of_genericPoint_notMem hη
      have _ : Subsingleton Γ(F.obj, U) := Module.subsingleton Γ(X, U) Γ(F.obj, U)
      exact Subsingleton.elim _ _

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
