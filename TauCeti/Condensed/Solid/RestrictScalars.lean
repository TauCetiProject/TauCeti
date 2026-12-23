/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.Condensed.RestrictScalars
public import TauCeti.Condensed.Solid
public import TauCeti.Condensed.Solid.Free

import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.Topology.LocallyConstant.Free

/-!
# Solidity and restriction of scalars

Let `A` be a commutative ring and `B` an `A`-algebra which is finitely presented as an `A`-module,
for example the quotient of `A` by a finitely generated ideal. This file proves that a condensed
`B`-module `M` is solid, in the sense of Mathlib's predicate `CondensedMod.IsSolid B`, if and only
if its restriction of scalars to `A` is solid in the sense of `CondensedMod.IsSolid A`
(`CondensedMod.isSolid_restrictScalars_iff`).

Write `R[S]^solid` as the condensed module `X ↦ Hom_ℤ(C(S, ℤ), C(X, R))` of `R`-valued measures on
the profinite set `S` (`TauCeti.locallyConstantIntDual`). The solidification map of `S` corresponds
to the Dirac measure, so that a condensed `R`-module `M` is solid if and only if evaluation at the
Dirac measure is a bijection from the morphisms `R[S]^solid ⟶ M` to `M(S)`, for every `S`
(`CondensedMod.isSolid_iff_bijective_app_mapAddMonoidHom`). A ring homomorphism `A →+* B` induces a
map from the `A`-valued to the `B`-valued measures (`TauCeti.locallyConstantIntDualMapRingHom`),
which preserves the Dirac measure. When `B` is finitely presented as an `A`-module, this map
exhibits `B[S]^solid` as the extension of scalars of `A[S]^solid`
(`TauCeti.bijective_locallyConstantIntDualMapRingHom_comp`), because tensoring with a finitely
presented module commutes with arbitrary products.

## References

* P. Scholze (joint work with D. Clausen), *Lectures on condensed mathematics*, Lecture V,
  Definition 5.1, and Lecture VII, Definition 7.1.
-/

public section

universe u

open CategoryTheory Opposite Condensed TensorProduct

namespace TauCeti

section Sections

variable (A : Type*) {B : Type*} [CommRing A] [Ring B] [Algebra A B]
  {W : Type*} [AddCommGroup W] {X : Type*} [TopologicalSpace X]

/-- The map `Hom_ℤ(W, C(X, A)) → Hom_ℤ(W, C(X, B))` induced by the structure map of an `A`-algebra
`B`, as an `A`-linear map. -/
private noncomputable def mapCoeff :
    (W →+ LocallyConstant X A) →ₗ[A] (W →+ LocallyConstant X B) where
  toFun μ := (LocallyConstant.mapₗ A (Algebra.linearMap A B)).toAddMonoidHom.comp μ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem mapCoeff_apply_apply_apply (μ : W →+ LocallyConstant X A) (w : W) (x : X) :
    mapCoeff A (B := B) μ w x = algebraMap A B (μ w x) := by
  simp [mapCoeff]

/-- The `B`-linear extension `b ⊗ m ↦ b • l m` of an `A`-linear map `l` to a `B`-module. This is
`LinearMap.liftBaseChange`, which is stated for commutative `B` only. -/
private def extendScalarsLift {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] (l : M →ₗ[A] N) : B ⊗[A] M →ₗ[B] N :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (M →ₗ[A] N) l)

private theorem extendScalarsLift_tmul {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] (l : M →ₗ[A] N) (b : B) (m : M) :
    extendScalarsLift A l (b ⊗ₜ m) = b • l m := by
  simp [extendScalarsLift]

variable (B W X) in
/-- For a free abelian group `W`, a compact space `X` and an `A`-algebra `B` which is finitely
presented as an `A`-module, `Hom_ℤ(W, C(X, B))` is the extension of scalars of
`Hom_ℤ(W, C(X, A))`: in coordinates this says that `B ⊗[A] -` commutes with products. -/
private theorem bijective_extendScalarsLift_mapCoeff [Module.FinitePresentation A B]
    [Module.Free ℤ W] [CompactSpace X] :
    Function.Bijective (extendScalarsLift (B := B) A (mapCoeff A (B := B) (W := W) (X := X))) := by
  let b := Module.Free.chooseBasis ℤ W
  let I := Module.Free.ChooseBasisIndex ℤ W
  let eA : (W →+ LocallyConstant X A) ≃ₗ[A] (I → LocallyConstant X A) :=
    addMonoidHomLequivInt A ≪≫ₗ (b.constr A).symm
  let eB : (W →+ LocallyConstant X B) ≃ₗ[A] (I → LocallyConstant X B) :=
    addMonoidHomLequivInt A ≪≫ₗ (b.constr A).symm
  have heA (μ) (i : I) : eA μ i = μ (b i) := by simp [eA]
  have heB (μ) (i : I) : eB μ i = μ (b i) := by simp [eB]
  have h (t : B ⊗[A] (W →+ LocallyConstant X A)) :
      eB (extendScalarsLift (B := B) A (mapCoeff A) t) =
        Pi.map (fun _ ↦ locallyConstantScalarRightHom A A B X)
          (piRightHom A A B (fun _ : I ↦ LocallyConstant X A) (eA.lTensor B t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul c μ =>
      ext i x
      simp [heA, heB, extendScalarsLift_tmul, mapCoeff_apply_apply_apply,
        Algebra.smul_def, Algebra.commutes]
    | add s t hs ht =>
      ext i x
      simpa using congrArg₂ (· + ·) (congrArg (fun f ↦ f i x) hs) (congrArg (fun f ↦ f i x) ht)
  rw [← eB.bijective.of_comp_iff']
  refine (congrArg Function.Bijective (funext h)).mpr ?_
  exact ((Function.Bijective.piMap fun _ ↦ locallyConstantScalarRightHom_bijective A A B X).comp
    (piRightHom_bijective_of_finitePresentation A)).comp (eA.lTensor B).bijective

variable [Module.FinitePresentation A B] [Module.Free ℤ W] [CompactSpace X]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

omit [Module A N] [IsScalarTower A B N] in
/-- Two `B`-linear maps out of `Hom_ℤ(W, C(X, B))` agree if they agree on the image of
`Hom_ℤ(W, C(X, A))`. -/
private theorem ext_mapCoeff {f g : (W →+ LocallyConstant X B) →ₗ[B] N}
    (h : ∀ μ, f (mapCoeff A μ) = g (mapCoeff A μ)) : f = g := by
  refine LinearMap.ext fun ν ↦ ?_
  obtain ⟨t, rfl⟩ := (bijective_extendScalarsLift_mapCoeff A B W X).2 ν
  induction t using TensorProduct.inductionOn with
  | tmul c μ => simp [extendScalarsLift_tmul, h]
  | add s t hs ht => simp [hs, ht]

/-- An `A`-linear map from `Hom_ℤ(W, C(X, A))` to a `B`-module extends to a `B`-linear map on
`Hom_ℤ(W, C(X, B))`. -/
private theorem exists_comp_mapCoeff_eq (φ : (W →+ LocallyConstant X A) →ₗ[A] N) :
    ∃ ψ : (W →+ LocallyConstant X B) →ₗ[B] N, ∀ μ, ψ (mapCoeff A μ) = φ μ := by
  let e := LinearEquiv.ofBijective _ (bijective_extendScalarsLift_mapCoeff A B W X)
  refine ⟨extendScalarsLift (B := B) A φ ∘ₗ e.symm.toLinearMap, fun μ ↦ ?_⟩
  have h : e.symm (mapCoeff A μ) = 1 ⊗ₜ μ := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e, extendScalarsLift_tmul]
  simp [h, extendScalarsLift_tmul]

end Sections

section RingHom

variable {R R' : Type (u + 1)} [Ring R] [Ring R'] (f : R →+* R')

/-- The map from the `R`-valued to the `R'`-valued measures on a profinite set `S` induced by a ring
homomorphism `f : R →+* R'`, as a morphism of condensed `R`-modules. -/
noncomputable def locallyConstantIntDualMapRingHom (S : Profinite.{u}) :
    locallyConstantIntDual R S ⟶
      (CondensedMod.restrictScalars f).obj (locallyConstantIntDual R' S) :=
  ObjectProperty.homMk
    { app T := ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars f).obj
          (ModuleCat.of R' (LocallyConstant S ℤ →+ LocallyConstant T.unop R')))
        { toFun μ := (LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ
          map_add' _ _ := AddMonoidHom.comp_add ..
          map_smul' r μ := AddMonoidHom.ext fun φ ↦ LocallyConstant.ext fun t ↦
            map_mul f r (μ φ t) }
      naturality _ _ _ := rfl }

@[simp]
theorem locallyConstantIntDualMapRingHom_hom_app_apply (S : Profinite.{u}) (T : CompHaus.{u}ᵒᵖ)
    (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R) :
    dsimp% (locallyConstantIntDualMapRingHom f S).hom.app T μ =
      (LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ :=
  (rfl)

/-- The change of coefficients of measures commutes with the pushforward of measures. -/
@[reassoc]
theorem locallyConstantIntDualMapRingHom_naturality {S S' : Profinite.{u}} (g : S ⟶ S') :
    locallyConstantIntDualMap R g ≫ locallyConstantIntDualMapRingHom f S' =
      locallyConstantIntDualMapRingHom f S ≫
        (CondensedMod.restrictScalars f).map (locallyConstantIntDualMap R' g) := by
  ext T μ : 4
  exact (congrArg ((locallyConstantIntDualMapRingHom f S').hom.app T)
    (locallyConstantIntDualMap_hom_app_apply g T μ)).trans
      (locallyConstantIntDualMap_hom_app_apply (R := R') g T
        ((LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ)).symm

end RingHom

/-- Let `B` be an algebra over a commutative ring `A` which is finitely presented as an `A`-module.
Then the `B`-valued measures on a profinite set `S` are the extension of scalars of the `A`-valued
ones: every morphism from `A[S]^solid` to the restriction of scalars of a condensed `B`-module `M`
extends uniquely to a morphism `B[S]^solid ⟶ M`. -/
theorem bijective_locallyConstantIntDualMapRingHom_comp (A : Type (u + 1)) {B : Type (u + 1)}
    [CommRing A] [Ring B] [Algebra A B] [Module.FinitePresentation A B] (S : Profinite.{u})
    (M : CondensedMod.{u} B) :
    Function.Bijective fun g : locallyConstantIntDual B S ⟶ M ↦
      locallyConstantIntDualMapRingHom (algebraMap A B) S ≫
        (CondensedMod.restrictScalars (algebraMap A B)).map g := by
  have : Module.Free ℤ (LocallyConstant S ℤ) := LocallyConstant.freeOfProfinite S
  -- The sections of `M` as `A`-modules, as in `ModuleCat.restrictScalars`.
  let _ (T : CompHaus.{u}ᵒᵖ) : Module A (M.obj.obj T) := Module.compHom _ (algebraMap A B)
  have (T : CompHaus.{u}ᵒᵖ) : IsScalarTower A B (M.obj.obj T) := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨fun g g' h ↦ ?_, fun g ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T ↦ ModuleCat.hom_ext ?_))
    exact ext_mapCoeff A fun μ ↦ congrArg (fun k ↦ k.hom.app T μ) h
  · -- The component of `g` over `T`, and its extension to the `B`-valued measures.
    let φ (T : CompHaus.{u}ᵒᵖ) :
        (LocallyConstant S ℤ →+ LocallyConstant T.unop A) →ₗ[A] M.obj.obj T :=
      { toFun μ := g.hom.app T μ
        map_add' μ ν := map_add (g.hom.app T).hom μ ν
        map_smul' a μ := map_smul (g.hom.app T).hom a μ }
    choose ψ hψ using fun T ↦ exists_comp_mapCoeff_eq (B := B) A (φ T)
    refine ⟨ObjectProperty.homMk
      { app T := ModuleCat.ofHom (ψ T)
        naturality T T' k := ModuleCat.hom_ext ?_ }, ?_⟩
    · refine ext_mapCoeff A fun μ ↦ ?_
      -- Both `A`-linear maps are the component of `g` over `T'` after restriction along `k`.
      have h₁ := hψ T' ((LocallyConstant.comapAddMonoidHom k.unop.hom.hom).comp μ)
      have h₂ := congrArg (M.obj.map k) (hψ T μ)
      exact h₁.trans ((CondensedMod.hom_naturality_apply A g k μ).trans h₂.symm)
    · ext T μ : 4
      exact hψ T μ

end TauCeti

namespace CondensedMod

open TauCeti

/-- A condensed `R`-module `M` is solid if and only if, for every profinite set `S`, evaluation at
the Dirac measure, the section `C(S, ℤ) → C(S, R)` of `R[S]^solid` over `S`, is a bijection from
the morphisms `R[S]^solid ⟶ M` to the sections of `M` over `S`. -/
theorem isSolid_iff_bijective_app_mapAddMonoidHom {R : Type (u + 1)} [Ring R]
    (M : CondensedMod.{u} R) :
    M.IsSolid ↔ ∀ S : Profinite.{u}, Function.Bijective
      fun g : locallyConstantIntDual R S ⟶ M ↦
        g.hom.app (op (profiniteToCompHaus.obj S))
          (LocallyConstant.mapAddMonoidHom (Int.castAddHom R) :
            LocallyConstant S ℤ →+ LocallyConstant S R) := by
  rw [isSolid_iff_bijective]
  refine forall_congr' fun S ↦ ?_
  let e := profiniteSolidIsoLocallyConstantIntDual R S
  refine ((profiniteToCompHaus.obj S).freeModuleHomEquiv.bijective.of_comp_iff' _).symm.trans <|
    (e.homFromEquiv.symm.bijective.of_comp_iff _).symm.trans <|
      iff_of_eq (congrArg Function.Bijective (funext fun g ↦ ?_))
  exact (congrArg (profiniteToCompHaus.obj S).freeModuleHomEquiv
    (Category.assoc _ e.hom g)).symm.trans
    ((CompHaus.freeModuleHomEquiv_postcomp _ _ g).trans
      (congrArg (g.hom.app (op (profiniteToCompHaus.obj S)))
        (freeModuleHomEquiv_profiniteSolidification_app_comp R S)))

/-- Let `B` be an algebra over a commutative ring `A` which is finitely presented as an `A`-module,
for example a quotient of `A` by a finitely generated ideal. A condensed `B`-module is solid if and
only if its restriction of scalars to `A` is solid. -/
@[simp]
theorem isSolid_restrictScalars_iff {A B : Type (u + 1)} [CommRing A] [Ring B] [Algebra A B]
    [Module.FinitePresentation A B] (M : CondensedMod.{u} B) :
    ((restrictScalars (algebraMap A B)).obj M).IsSolid ↔ M.IsSolid := by
  simp only [isSolid_iff_bijective_app_mapAddMonoidHom]
  refine forall_congr' fun S ↦ ?_
  refine ((bijective_locallyConstantIntDualMapRingHom_comp A S M).of_comp_iff _).symm.trans <|
    iff_of_eq (congrArg Function.Bijective (funext fun g ↦ ?_))
  -- The change of coefficients sends the Dirac measure to the Dirac measure.
  have h : (LocallyConstant.mapAddMonoidHom (algebraMap A B).toAddMonoidHom).comp
      (LocallyConstant.mapAddMonoidHom (Int.castAddHom A)) =
      (LocallyConstant.mapAddMonoidHom (Int.castAddHom B) :
        LocallyConstant S ℤ →+ LocallyConstant S B) := by
    ext φ x
    simp
  exact congrArg (g.hom.app (op (profiniteToCompHaus.obj S))) h

end CondensedMod
