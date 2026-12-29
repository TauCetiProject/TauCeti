/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Condensed.RestrictScalars
public import TauCeti.Condensed.Solid.Free

import TauCeti.Algebra.Algebra.ULift
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Noetherian.ULift
import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.MapCoeff

/-!
# Solidity and restriction of scalars

Let `A` be a commutative ring and `B` an `A`-algebra which is finitely presented as an `A`-module,
for example the quotient of `A` by a finitely generated ideal. This file proves that a condensed
`B`-module `M` is solid, in the sense of Mathlib's predicate `CondensedMod.IsSolid B`, if and only
if its restriction of scalars to `A` is solid in the sense of `CondensedMod.IsSolid A`
(`CondensedMod.isSolid_restrictScalars_iff`).

Write `R[S]^solid` as the condensed module `X ↦ Hom_ℤ(C(S, ℤ), C(X, R))` of `R`-valued measures on
the profinite set `S` (`TauCeti.locallyConstantIntDual`). A condensed `R`-module `M` is solid if and
only if evaluation at the Dirac measure is a bijection from the morphisms `R[S]^solid ⟶ M` to
`M(S)`, for every `S` (`CondensedMod.isSolid_iff_bijective_app_mapAddMonoidHom`).

A ring homomorphism `A →+* B` induces a map from the `A`-valued to the `B`-valued measures
(`RingHom.mapLocallyConstantIntDual`), which is functorial in the ring and preserves the Dirac
measure. When `B` is finitely presented as an `A`-module, this map exhibits `B[S]^solid` as the
extension of scalars of `A[S]^solid` (`TauCeti.bijective_mapLocallyConstantIntDual_comp`). On
sections this is `TauCeti.locallyConstantHomBaseChange`.

If `R` is finitely generated as an abelian group, restriction along a ring homomorphism `S →+* R`
from a commutative ring with finitely generated kernel detects solidity
(`RingHom.isSolid_restrictScalars_iff`).

## References

* P. Scholze (joint work with D. Clausen), *Lectures on condensed mathematics*, Lecture V,
  Definition 5.1, and Lecture VII, Definition 7.1.
-/

public section

universe u

open CategoryTheory Opposite Condensed

namespace TauCeti

section RingHom

variable {R R' : Type (u + 1)} [Ring R] [Ring R'] (f : R →+* R')

/-- The map from the `R`-valued to the `R'`-valued measures on a profinite set `S` induced by a ring
homomorphism `f : R →+* R'`, as a morphism of condensed `R`-modules. -/
noncomputable def _root_.RingHom.mapLocallyConstantIntDual (S : Profinite.{u}) :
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
theorem _root_.RingHom.mapLocallyConstantIntDual_hom_app_apply (S : Profinite.{u})
    (T : CompHaus.{u}ᵒᵖ) (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop R) :
    dsimp% (f.mapLocallyConstantIntDual S).hom.app T μ =
      (LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ :=
  (rfl)

/-- The change of coefficients of measures commutes with the pushforward of measures. -/
@[reassoc]
theorem _root_.RingHom.mapLocallyConstantIntDual_naturality {S S' : Profinite.{u}} (g : S ⟶ S') :
    locallyConstantIntDualMap R g ≫ f.mapLocallyConstantIntDual S' =
      f.mapLocallyConstantIntDual S ≫
        (CondensedMod.restrictScalars f).map (locallyConstantIntDualMap R' g) := by
  ext T μ : 4
  -- The components of the two composites are the composites of the components, by definition.
  refine (congrArg ((f.mapLocallyConstantIntDual S').hom.app T)
    (locallyConstantIntDualMap_hom_app_apply g T μ)).trans ?_
  refine (f.mapLocallyConstantIntDual_hom_app_apply S' T _).trans ?_
  refine Eq.trans ?_ (congrArg ((locallyConstantIntDualMap R' g).hom.app T)
    (f.mapLocallyConstantIntDual_hom_app_apply S T μ)).symm
  exact (locallyConstantIntDualMap_hom_app_apply (R := R') g T
    ((LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ)).symm

/-- The change of coefficients of measures along the identity is the identity, under
`CondensedMod.restrictScalarsId`. -/
@[simp]
theorem _root_.Profinite.mapLocallyConstantIntDual_id (S : Profinite.{u}) :
    (RingHom.id R).mapLocallyConstantIntDual S =
      (CondensedMod.restrictScalarsId R).inv.app (locallyConstantIntDual R S) := by
  ext T μ : 4
  refine ((RingHom.id R).mapLocallyConstantIntDual_hom_app_apply S T μ).trans ?_
  refine Eq.trans ?_ (congrArg (fun k ↦ k.hom μ)
    (CondensedMod.restrictScalarsId_inv_app_hom_app (locallyConstantIntDual R S) T)).symm
  refine Eq.trans ?_ (ModuleCat.restrictScalarsId'App_inv_apply
    (RingHom.id R) rfl ((locallyConstantIntDual R S).obj.obj T) μ).symm
  exact AddMonoidHom.ext fun φ ↦ LocallyConstant.ext fun t ↦ rfl

/-- The change of coefficients of measures along a composition is the composition of the changes of
coefficients, under `CondensedMod.restrictScalarsComp`. -/
theorem _root_.RingHom.mapLocallyConstantIntDual_comp {R'' : Type (u + 1)} [Ring R'']
    (g : R' →+* R'') (S : Profinite.{u}) :
    (g.comp f).mapLocallyConstantIntDual S =
      f.mapLocallyConstantIntDual S ≫
        (CondensedMod.restrictScalars f).map (g.mapLocallyConstantIntDual S) ≫
          (CondensedMod.restrictScalarsComp f g).inv.app (locallyConstantIntDual R'' S) := by
  ext T μ : 4
  refine ((g.comp f).mapLocallyConstantIntDual_hom_app_apply S T μ).trans ?_
  -- The component of the composite on the right is, by definition, the component of
  -- `restrictScalarsComp` applied to the two successive changes of coefficients of `μ`.
  refine Eq.trans ?_ (congrArg (fun k ↦ k.hom ((LocallyConstant.mapAddMonoidHom
    g.toAddMonoidHom).comp ((LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ)))
    (CondensedMod.restrictScalarsComp_inv_app_hom_app f g (locallyConstantIntDual R'' S) T)).symm
  refine Eq.trans ?_ (ModuleCat.restrictScalarsComp'App_inv_apply
    f g (g.comp f) rfl ((locallyConstantIntDual R'' S).obj.obj T)
    ((LocallyConstant.mapAddMonoidHom g.toAddMonoidHom).comp
      ((LocallyConstant.mapAddMonoidHom f.toAddMonoidHom).comp μ))).symm
  exact AddMonoidHom.ext fun φ ↦ LocallyConstant.ext fun t ↦ rfl

end RingHom

/-- Over each `T`, the change of coefficients of measures along the structure map of an algebra is
`locallyConstantHomMapCoeff`. -/
private theorem mapLocallyConstantIntDual_algebraMap_app_apply {A B : Type (u + 1)} [CommRing A]
    [Ring B] [Algebra A B] (S : Profinite.{u}) (T : CompHaus.{u}ᵒᵖ)
    (μ : LocallyConstant S ℤ →+ LocallyConstant T.unop A) :
    dsimp% ((algebraMap A B).mapLocallyConstantIntDual S).hom.app T μ =
      locallyConstantHomMapCoeff A B _ _ μ := by
  refine ((algebraMap A B).mapLocallyConstantIntDual_hom_app_apply S T μ).trans
    (AddMonoidHom.ext fun φ ↦ LocallyConstant.ext fun t ↦ ?_)
  simp

/-- Let `B` be an algebra over a commutative ring `A` which is finitely presented as an `A`-module.
Then the `B`-valued measures on a profinite set `S` are the extension of scalars of the `A`-valued
ones: every morphism from `A[S]^solid` to the restriction of scalars of a condensed `B`-module `M`
extends uniquely to a morphism `B[S]^solid ⟶ M`. -/
theorem bijective_mapLocallyConstantIntDual_comp (A : Type (u + 1)) {B : Type (u + 1)}
    [CommRing A] [Ring B] [Algebra A B] [Module.FinitePresentation A B] (S : Profinite.{u})
    (M : CondensedMod.{u} B) :
    Function.Bijective fun g : locallyConstantIntDual B S ⟶ M ↦
      (algebraMap A B).mapLocallyConstantIntDual S ≫
        (CondensedMod.restrictScalars (algebraMap A B)).map g := by
  have : Module.Free ℤ (LocallyConstant S ℤ) := LocallyConstant.freeOfProfinite S
  -- The sections of `M` as `A`-modules, as in `ModuleCat.restrictScalars`.
  let _ (T : CompHaus.{u}ᵒᵖ) : Module A (M.obj.obj T) := Module.compHom _ (algebraMap A B)
  have (T : CompHaus.{u}ᵒᵖ) : IsScalarTower A B (M.obj.obj T) :=
    IsScalarTower.of_compHom A B (M.obj.obj T)
  refine ⟨fun g g' h ↦ ?_, fun g ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T ↦ ModuleCat.hom_ext ?_))
    refine locallyConstantHomMapCoeff_ext A fun μ ↦ ?_
    rw [← mapLocallyConstantIntDual_algebraMap_app_apply]
    -- By definition, the component of each composite in `h` sends `μ` to the component of `g` or
    -- `g'` at the image of `μ`, since restriction of scalars does not change the underlying map.
    exact congrArg (fun k ↦ k.hom.app T μ) h
  · -- The component of `g` over `T`, and its extension to the `B`-valued measures.
    let φ (T : CompHaus.{u}ᵒᵖ) :
        (LocallyConstant S ℤ →+ LocallyConstant T.unop A) →ₗ[A] M.obj.obj T :=
      (g.hom.app T).hom
    have hψ (T) := locallyConstantHomLift_mapCoeff (B := B) A (φ T)
    refine ⟨ObjectProperty.homMk
      { app T := ModuleCat.ofHom (locallyConstantHomLift A (φ T))
        naturality T T' k := ModuleCat.hom_ext ?_ }, ?_⟩
    · refine locallyConstantHomMapCoeff_ext A fun μ ↦ ?_
      -- Both `A`-linear maps are the component of `g` over `T'` after restriction along `k`.
      have h₁ := hψ T' ((LocallyConstant.comapAddMonoidHom k.unop.hom.hom).comp μ)
      rw [locallyConstantHomMapCoeff_comapAddMonoidHom_comp] at h₁
      -- By definition, the `A`-module structure on the sections chosen above is that of the
      -- restriction of scalars of `M`, so naturality of `g` applies to `M.obj.map k`.
      have h₂ := congrArg (M.obj.map k) (hψ T μ)
      exact h₁.trans ((CondensedMod.hom_naturality_apply A g k μ).trans h₂.symm)
    · ext T μ : 4
      -- The component of the composite is, by definition, the composite of the components.
      exact (congrArg (locallyConstantHomLift A (φ T))
        (mapLocallyConstantIntDual_algebraMap_app_apply S T μ)).trans (hψ T μ)

end TauCeti

namespace CondensedMod

open TauCeti

/-- Let `B` be an algebra over a commutative ring `A` which is finitely presented as an `A`-module,
for example a quotient of `A` by a finitely generated ideal. A condensed `B`-module is solid if and
only if its restriction of scalars to `A` is solid. -/
@[simp]
theorem isSolid_restrictScalars_iff {A B : Type (u + 1)} [CommRing A] [Ring B] [Algebra A B]
    [Module.FinitePresentation A B] (M : CondensedMod.{u} B) :
    ((restrictScalars (algebraMap A B)).obj M).IsSolid ↔ M.IsSolid := by
  simp only [isSolid_iff_bijective_app_mapAddMonoidHom]
  refine forall_congr' fun S ↦ ?_
  refine ((bijective_mapLocallyConstantIntDual_comp A S M).of_comp_iff _).symm.trans <|
    iff_of_eq (congrArg Function.Bijective (funext fun g ↦ ?_))
  -- The change of coefficients sends the Dirac measure to the Dirac measure.
  have h := (algebraMap A B).mapAddMonoidHom_comp_intCast (X := S)
  -- The component of the composite is, by definition, the component of `g` applied to the
  -- component of the change of coefficients, since restriction of scalars keeps the underlying map.
  exact congrArg (g.hom.app (op (profiniteToCompHaus.obj S)))
    (((algebraMap A B).mapLocallyConstantIntDual_hom_app_apply S _ _).trans h)

variable {R : Type (u + 1)} [Ring R]

attribute [local instance] ULift.algebra' in
/-- For a ring `R` finite over the integers, restricting a condensed `R`-module along a
map from a commutative ring with finitely generated kernel detects solidity. -/
theorem _root_.RingHom.isSolid_restrictScalars_iff {S : Type (u + 1)}
    [CommRing S] [Module.Finite ℤ R]
    (φ : S →+* R) (hker : (RingHom.ker φ).FG) (A : CondensedMod.{u} R) :
    ((restrictScalars φ).obj A).IsSolid ↔ A.IsSolid := by
  -- The quotient by the kernel is finite over both the coefficient ring and the integers.
  let C := S ⧸ RingHom.ker φ
  let j : C →+* R := RingHom.kerLift φ
  have : Module.Finite ℤ C := Module.Finite.of_injective j.toIntAlgHom.toLinearMap
    (RingHom.kerLift_injective φ)
  have : Module.Finite (ULift.{u + 1} ℤ) C := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (ULift.{u + 1} ℤ) R := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.FinitePresentation (ULift.{u + 1} ℤ) C := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation (ULift.{u + 1} ℤ) R := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation S C := Module.FinitePresentation.quotient hker
  have hφ : φ = j.comp (algebraMap S C) :=
    RingHom.ext fun p ↦ (RingHom.kerLift_mk φ p).symm
  have e₁ := ObjectProperty.prop_iff_of_iso (IsSolid S)
    ((restrictScalarsComp (algebraMap S C) j).app A)
  have e₂ := ObjectProperty.prop_iff_of_iso (IsSolid (ULift.{u + 1} ℤ))
    ((restrictScalarsComp (algebraMap (ULift.{u + 1} ℤ) C) j).app A)
  have hj : j.comp (algebraMap (ULift.{u + 1} ℤ) C) = algebraMap (ULift.{u + 1} ℤ) R :=
    RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, ULift.algebraMap_int_apply, ULift.algebraMap_int_apply, map_intCast]
  rw [hj] at e₂
  rw [hφ]
  exact e₁.trans <| (CondensedMod.isSolid_restrictScalars_iff ((restrictScalars j).obj A)).trans <|
    (CondensedMod.isSolid_restrictScalars_iff (A := ULift.{u + 1} ℤ)
      ((restrictScalars j).obj A)).symm.trans <|
      e₂.symm.trans (CondensedMod.isSolid_restrictScalars_iff (A := ULift.{u + 1} ℤ) A)

end CondensedMod
