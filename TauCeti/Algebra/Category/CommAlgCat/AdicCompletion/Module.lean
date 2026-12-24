/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic
public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Module

/-!
# Adic completion and completed base change of algebras on underlying modules

Let `I` be an ideal of a commutative ring `R`. The underlying `R`-module of the completion of an
`R`-algebra `A` along `I.map (algebraMap R A)` is the module-level `I`-adic completion of the
underlying `R`-module of `A`, naturally in `A` (`CommAlgCat.adicCompletionModuleIso`). No
finiteness of `I` is needed.

Let `R → S` be a map of commutative rings and `I` a finitely generated ideal of `R`. For an
`R`-algebra `A`, the completed base change `(S ⊗[R] A)^` of `A` is an `S`-algebra. Its underlying
`S`-module is the module-level completion along `I.map (algebraMap R S)` of the base change
`S ⊗[R] A` of the underlying `R`-module of `A`, naturally in `A`
(`CommAlgCat.completedExtendScalarsModuleIso`). The module-level side is a composite of
additive functors of modules.

## Main definitions

* `CommAlgCat.adicCompletionModuleIso`: the natural isomorphism between `ModuleCat.adicCompletion I`
  of the underlying `R`-module and the underlying `R`-module of `CommAlgCat.adicCompletion R I`. Its
  components are `AdicCompletion.mapAlgebraMapLinearEquiv`
  (`CommAlgCat.adicCompletionModuleIso_hom_app_apply`,
  `CommAlgCat.adicCompletionModuleIso_inv_app_apply`), so it sends the class of `a` to
  the class of `a` (`CommAlgCat.adicCompletionModuleIso_hom_app_of`,
  `CommAlgCat.adicCompletionModuleIso_inv_app_of`).
* `CommAlgCat.completedExtendScalarsModuleIso`: the natural isomorphism between
  `ModuleCat.adicCompletion (I.map (algebraMap R S))` of `ModuleCat.extendScalars (algebraMap R S)`
  of the underlying `R`-module, and the underlying `S`-module of
  `CommAlgCat.completedExtendScalars R S I hI`. It sends the class of `s ⊗ a` to the class of
  `s ⊗ a` (`CommAlgCat.completedExtendScalarsModuleIso_hom_app_of`,
  `CommAlgCat.completedExtendScalarsModuleIso_inv_app_of`).
-/

public section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

universe u v w

namespace CommAlgCat

section AdicCompletion

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The underlying `R`-module of the completion of an `R`-algebra `A` along
`I.map (algebraMap R A)` is the module-level `I`-adic completion of the underlying `R`-module of
`A`, naturally in `A`. -/
noncomputable def adicCompletionModuleIso :
    forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙
        ModuleCat.adicCompletion I ≅
      adicCompletion.{u, w} R I ⋙ forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
        forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) :=
  NatIso.ofComponents (fun A ↦ (AdicCompletion.mapAlgebraMapLinearEquiv I A A).toModuleIso)
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      simp only [Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearEquiv.toModuleIso_hom, forget₂_algCat_map, AlgCat.forget₂_module_map,
        AlgCat.hom_ofHom, hom_ofHom, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply]
      exact AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom I f.hom (x := x)

/-- The component of `adicCompletionModuleIso` at `A` is `AdicCompletion.mapAlgebraMapLinearEquiv`,
whose coordinates are given by `AdicCompletion.val_mapAlgebraMapLinearEquiv`. -/
theorem adicCompletionModuleIso_hom_app_apply (A : CommAlgCat.{w} R) (x : AdicCompletion I A) :
    ((adicCompletionModuleIso.{u, w} R I).hom.app A).hom x =
      AdicCompletion.mapAlgebraMapLinearEquiv I A A x := by
  simp only [adicCompletionModuleIso, NatIso.ofComponents_hom_app, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]

/-- The component of the inverse of `adicCompletionModuleIso` at `A` is the inverse of
`AdicCompletion.mapAlgebraMapLinearEquiv`, whose coordinates are given by
`AdicCompletion.val_mapAlgebraMapLinearEquiv_symm`. -/
theorem adicCompletionModuleIso_inv_app_apply (A : CommAlgCat.{w} R)
    (x : AdicCompletion (I.map (algebraMap R A)) A) :
    ((adicCompletionModuleIso.{u, w} R I).inv.app A).hom x =
      (AdicCompletion.mapAlgebraMapLinearEquiv I A A).symm x := by
  simp only [adicCompletionModuleIso, NatIso.ofComponents_inv_app, LinearEquiv.toModuleIso_inv,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]

/-- `adicCompletionModuleIso` sends the class of `a` to the class of `a`. -/
@[simp]
theorem adicCompletionModuleIso_hom_app_of (A : CommAlgCat.{w} R) (a : A) :
    dsimp% only [Functor.comp_obj, forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((adicCompletionModuleIso.{u, w} R I).hom.app A).hom (AdicCompletion.of I A a) =
        AdicCompletion.of (I.map (algebraMap R A)) A a) :=
  (adicCompletionModuleIso_hom_app_apply R I A _).trans
    (AdicCompletion.mapAlgebraMapLinearEquiv_of I A A a)

/-- The inverse of `adicCompletionModuleIso` sends the class of `a` to the class of `a`. -/
@[simp]
theorem adicCompletionModuleIso_inv_app_of (A : CommAlgCat.{w} R) (a : A) :
    dsimp% only [Functor.comp_obj, forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((adicCompletionModuleIso.{u, w} R I).inv.app A).hom
          (AdicCompletion.of (I.map (algebraMap R A)) A a) =
        AdicCompletion.of I A a) :=
  (adicCompletionModuleIso_inv_app_apply R I A _).trans
    (AdicCompletion.mapAlgebraMapLinearEquiv_symm_of I A A a)

end AdicCompletion

section CompletedBaseChange

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (hI : I.FG)

/-- The underlying `S`-module of the completed base change `(S ⊗[R] A)^` of an `R`-algebra `A` is
the module-level `I.map (algebraMap R S)`-adic completion of the base change of the underlying
`R`-module of `A`, naturally in `A`: `extendScalarsModuleIso` followed by
`adicCompletionModuleIso`. The hypothesis `hI` is only there to state `completedExtendScalars`. -/
noncomputable def completedExtendScalarsModuleIso :
    forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R) ⋙
        forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R) ⋙
        ModuleCat.extendScalars (algebraMap R S) ⋙
        ModuleCat.adicCompletion (I.map (algebraMap R S)) ≅
      completedExtendScalars.{u, v, w} R S I hI ⋙ ObjectProperty.ι _ ⋙
        forget₂ (CommAlgCat.{max v w} S) (AlgCat.{max v w} S) ⋙
        forget₂ (AlgCat.{max v w} S) (ModuleCat.{max v w} S) :=
  Functor.isoWhiskerRight (extendScalarsModuleIso.{u, v, max v w} R S)
      (ModuleCat.adicCompletion (I.map (algebraMap R S))) ≪≫
    Functor.isoWhiskerLeft (extendScalars.{u, v, max v w} R S)
      (adicCompletionModuleIso.{v, max v w} S (I.map (algebraMap R S)))

/-- `completedExtendScalarsModuleIso` sends the class of `s ⊗ a` to the class of `s ⊗ a`. -/
@[simp]
theorem completedExtendScalarsModuleIso_hom_app_of (A : CommAlgCat.{max v w} R) (s : S) (a : A) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj,
      forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((completedExtendScalarsModuleIso.{u, v, w} R S I hI).hom.app A).hom
          (AdicCompletion.of _ _ (s ⊗ₜ[R, algebraMap R S] a)) =
        AdicCompletion.of ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] A))) (S ⊗[R] A)
          (s ⊗ₜ[R] a)) := by
  simp only [completedExtendScalarsModuleIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.restrictScalars_apply]
  -- `rw` and `simp` cannot use `ModuleCat.adicCompletion_map_hom_of` here: the two module
  -- structures on the base change (through `ModuleCat.extendScalars` and through the algebra)
  -- agree only up to unfolding, so the chain is assembled as a term.
  exact (congrArg ((adicCompletionModuleIso S (I.map (algebraMap R S))).hom.app
      ((extendScalars R S).obj A)).hom
    ((ModuleCat.adicCompletion_map_hom_of _ _ _).trans
      (congrArg _ (extendScalarsModuleIso_hom_app_tmul R S A s a)))).trans
    (adicCompletionModuleIso_hom_app_of S _ ((extendScalars R S).obj A) (s ⊗ₜ[R] a))

/-- The inverse of `completedExtendScalarsModuleIso` sends the class of `s ⊗ a` to the class of
`s ⊗ a`. -/
@[simp]
theorem completedExtendScalarsModuleIso_inv_app_of (A : CommAlgCat.{max v w} R) (s : S) (a : A) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj,
      forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((completedExtendScalarsModuleIso.{u, v, w} R S I hI).inv.app A).hom
          (AdicCompletion.of ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] A))) (S ⊗[R] A)
            (s ⊗ₜ[R] a)) =
        AdicCompletion.of (I.map (algebraMap R S))
          ((ModuleCat.extendScalars (algebraMap R S)).obj
            ((forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R)).obj
              ((forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R)).obj A)))
          (s ⊗ₜ[R, algebraMap R S] a)) := by
  rw [← completedExtendScalarsModuleIso_hom_app_of R S I hI, ← ModuleCat.comp_apply,
    Iso.hom_inv_id_app]
  -- `rw` cannot use `ModuleCat.id_apply` here: the identity is on the composite functor's value at
  -- `A`, which agrees with the module that the completion class lives in only up to unfolding.
  exact ModuleCat.id_apply _ _

end CompletedBaseChange

end CommAlgCat
