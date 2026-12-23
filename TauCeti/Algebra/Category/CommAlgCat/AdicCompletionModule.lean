/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion
public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.AdicCompletion.Extended

/-!
# Completed base change of algebras on underlying modules

Let `R → S` be a map of commutative rings and `I` a finitely generated ideal of `R`. For an
`R`-algebra `A`, the completed base change `(S ⊗[R] A)^` of `A` is an `S`-algebra. Its underlying
`S`-module is the module-level completion along `I.map (algebraMap R S)` of the base change
`S ⊗[R] A` of the underlying `R`-module of `A`, naturally in `A`
(`CommAlgCat.completedExtendScalarsModuleIso`). The module-level side is a composite of
additive functors of modules.

## Main definitions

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

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (hI : I.FG)

/-- The underlying `S`-module of the completed base change `(S ⊗[R] A)^` of an `R`-algebra `A` is
the module-level `I.map (algebraMap R S)`-adic completion of the base change of the underlying
`R`-module of `A`, naturally in `A`. -/
noncomputable def completedExtendScalarsModuleIso :
    forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R) ⋙
        forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R) ⋙
        ModuleCat.extendScalars (algebraMap R S) ⋙
        ModuleCat.adicCompletion (I.map (algebraMap R S)) ≅
      completedExtendScalars.{u, v, w} R S I hI ⋙ ObjectProperty.ι _ ⋙
        forget₂ (CommAlgCat.{max v w} S) (AlgCat.{max v w} S) ⋙
        forget₂ (AlgCat.{max v w} S) (ModuleCat.{max v w} S) :=
  NatIso.ofComponents
    (fun A ↦ (ModuleCat.adicCompletion _).mapIso (ModuleCat.extendScalarsAlgebraMapIso _) ≪≫
      (AdicCompletion.mapAlgebraMapLinearEquiv _ ((extendScalars R S).obj A)
        ((extendScalars R S).obj A)).toModuleIso)
    fun {A B} f ↦ by
      -- Move the base change of `f` across `extendScalarsAlgebraMapIso` inside the completion,
      -- then compare the module and algebra completions of `S ⊗ f`.
      have hφ := congrArg ModuleCat.Hom.hom
        (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := S)
          ((forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R)).map
            ((forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R)).map f)))
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.restrictScalars_apply,
        LinearEquiv.toModuleIso_hom]
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hφ
      rw [AdicCompletion.map_comp_apply, hφ, ← AdicCompletion.map_comp_apply]
      -- `LinearMap.baseChange S` of the underlying linear map of `f` is by definition
      -- `AlgebraTensorModule.map LinearMap.id f.hom.toLinearMap`, the linear map of `S ⊗ f`.
      have hb : LinearMap.baseChange S ((forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R)).map
          ((forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R)).map f)).hom =
          (Algebra.TensorProduct.map (AlgHom.id S S) f.hom).toLinearMap :=
        (Algebra.TensorProduct.toLinearMap_map (AlgHom.id S S) f.hom).symm
      rw [hb]
      -- The remaining right side is `mapₐ` of the same algebra map, up to unfolding the functors.
      exact (AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom _
        (Algebra.TensorProduct.map (AlgHom.id S S) f.hom) (x := _)).trans rfl

/-- `completedExtendScalarsModuleIso` sends the class of `s ⊗ a` to the class of `s ⊗ a`. -/
@[simp]
theorem completedExtendScalarsModuleIso_hom_app_of (A : CommAlgCat.{max v w} R) (s : S) (a : A) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj,
      forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((completedExtendScalarsModuleIso.{u, v, w} R S I hI).hom.app A).hom
          (AdicCompletion.of _ _ (s ⊗ₜ[R, algebraMap R S] a)) =
        AdicCompletion.of ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] A))) (S ⊗[R] A)
          (s ⊗ₜ[R] a)) := by
  simp only [completedExtendScalarsModuleIso, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Functor.mapIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearMap.restrictScalars_apply]
  -- `rw` and `simp` cannot use `AdicCompletion.map_of` here: the two module structures on the
  -- base change (through `ModuleCat.extendScalars` and through the algebra) agree only up to
  -- unfolding, so the chain is assembled as a term.
  exact (congrArg (AdicCompletion.mapAlgebraMapLinearEquiv _ _ _)
    ((AdicCompletion.map_of _ _ _).trans
      (congrArg _ (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul
        ((forget₂ (AlgCat.{max v w} R) (ModuleCat.{max v w} R)).obj
          ((forget₂ (CommAlgCat.{max v w} R) (AlgCat.{max v w} R)).obj A)) s a)))).trans
    (AdicCompletion.mapAlgebraMapLinearEquiv_of _ _ _ _)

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
  rfl

end CommAlgCat
