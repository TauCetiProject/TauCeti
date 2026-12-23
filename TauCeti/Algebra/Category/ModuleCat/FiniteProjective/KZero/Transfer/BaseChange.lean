/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Base change for the transfer on projective `K₀`

Let

```text
R  →  S
↓     ↓
R' →  S'
```

be a pushout square of commutative rings, so `S' = R' ⊗[R] S`, whose horizontal maps make `S` and
`S'` finitely generated projective modules over `R` and `R'`. Then the transfer
`RingHom.finiteProjectiveModulesK0Restrict` along the horizontal maps commutes with extension of
scalars along the vertical maps: `R' ⊗[R] M ≃ S' ⊗[S] M` as `R'`-modules, for every `S`-module `M`.

## Main results

* `RingHom.map_extendScalars_finiteProjectiveModulesK0Restrict`: transfer commutes with base change
  on projective `K₀`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2.8, for
  the transfer on `K₀`.
-/

public section

open CategoryTheory TauCeti

open scoped TensorProduct

universe u

namespace RingHom

variable {R S : Type u} (R' S' : Type u) [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R R' S S']

/-- **Base change for the transfer on projective `K₀`.** In a pushout square `S' = R' ⊗[R] S` of
commutative rings, extending the transfer of `x : K₀(S)` from `R` to `R'` is the transfer to `R'` of
the extension of `x` from `S` to `S'`. -/
theorem map_extendScalars_finiteProjectiveModulesK0Restrict
    (hfin : letI := (algebraMap R S).toModule; Module.Finite R S)
    (hproj : letI := (algebraMap R S).toModule; Module.Projective R S)
    (hfin' : letI := (algebraMap R' S').toModule; Module.Finite R' S')
    (hproj' : letI := (algebraMap R' S').toModule; Module.Projective R' S')
    (x : SplitK0.{u} (finiteProjectiveModules S).FullSubcategory) :
    SplitK0.map.{u, u} (algebraMap R R').finiteProjectiveModulesExtendScalars
        ((algebraMap R S).finiteProjectiveModulesK0Restrict hfin hproj x) =
      (algebraMap R' S').finiteProjectiveModulesK0Restrict hfin' hproj'
        (SplitK0.map.{u, u} (algebraMap S S').finiteProjectiveModulesExtendScalars x) := by
  suffices h : (SplitK0.map.{u, u} (algebraMap R R').finiteProjectiveModulesExtendScalars).comp
      ((algebraMap R S).finiteProjectiveModulesK0Restrict hfin hproj) =
        ((algebraMap R' S').finiteProjectiveModulesK0Restrict hfin' hproj').comp
          (SplitK0.map.{u, u} (algebraMap S S').finiteProjectiveModulesExtendScalars) from
    DFunLike.congr_fun h x
  refine SplitK0.hom_ext fun M ↦ ?_
  let : Module R M.obj := Module.compHom M.obj (algebraMap R S)
  have : IsScalarTower R S M.obj := .of_algebraMap_smul fun _ _ ↦ rfl
  let P := ((algebraMap R S).finiteProjectiveModulesRestrictScalars hfin hproj).obj M
  -- `R' ⊗[R] M`, and `S' ⊗[S] M` with scalars restricted to `R'`
  let e₁ : ((algebraMap R R').finiteProjectiveModulesExtendScalars.obj P).obj ≃ₗ[R']
      R' ⊗[R] M.obj :=
    (eqToIso ((algebraMap R R').finiteProjectiveModulesExtendScalars_obj_obj P)).toLinearEquiv ≪≫ₗ
      BalancedExtension.congr (algebraMap R R')
        (finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv hfin hproj M) ≪≫ₗ
      BalancedExtension.tensorProductEquiv R R' M.obj
  let e₂ : ((algebraMap S S').finiteProjectiveModulesExtendScalars.obj M).obj ≃ₗ[S']
      S' ⊗[S] M.obj :=
    (eqToIso ((algebraMap S S').finiteProjectiveModulesExtendScalars_obj_obj M)).toLinearEquiv ≪≫ₗ
      BalancedExtension.tensorProductEquiv S S' M.obj
  simp only [AddMonoidHom.comp_apply, SplitK0.map_of,
    (algebraMap R S).finiteProjectiveModulesK0Restrict_of hfin hproj]
  exact ((algebraMap R' S').finiteProjectiveModulesK0Restrict_of_linearEquiv hfin' hproj' _ _
    ((ModuleCat.restrictScalars (algebraMap R' S')).mapIso e₂.toModuleIso ≪≫
      ModuleCat.restrictScalarsAlgebraMapIso (R := R') (S := S') (S' ⊗[S] M.obj) ≪≫
      (Algebra.IsPushout.cancelBaseChange R R' S S' M.obj).toModuleIso ≪≫
      e₁.symm.toModuleIso).toLinearEquiv).symm

end RingHom
