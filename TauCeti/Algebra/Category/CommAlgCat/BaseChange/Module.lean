/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Base change of algebras on underlying modules

For an `R`-algebra `S`, the underlying `S`-module of the base change `S ⊗[R] A` of an `R`-algebra
`A` is the extension of scalars of the underlying `R`-module of `A`, naturally in `A`.

## Main definitions

* `CommAlgCat.extendScalarsModuleIso`: the natural isomorphism between `ModuleCat.extendScalars`
  of the underlying `R`-module and the underlying `S`-module of `CommAlgCat.extendScalars`. It
  sends `s ⊗ a` to `s ⊗ a` (`CommAlgCat.extendScalarsModuleIso_hom_app_tmul`,
  `CommAlgCat.extendScalarsModuleIso_inv_app_tmul`).
-/

public section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

universe u v w

namespace CommAlgCat

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The underlying `S`-module of the base change `S ⊗[R] A` of an `R`-algebra `A` is the extension
of scalars of the underlying `R`-module of `A`, naturally in `A`. -/
noncomputable def extendScalarsModuleIso :
    forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙
        ModuleCat.extendScalars (algebraMap R S) ≅
      extendScalars.{u, v, w} R S ⋙ forget₂ (CommAlgCat.{max v w} S) (AlgCat.{max v w} S) ⋙
        forget₂ (AlgCat.{max v w} S) (ModuleCat.{max v w} S) :=
  NatIso.ofComponents (fun A ↦ ModuleCat.extendScalarsAlgebraMapIso
      ((forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)).obj
        ((forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R)).obj A)))
    -- `LinearMap.baseChange S` of the underlying linear map of `f` is by definition
    -- `AlgebraTensorModule.map LinearMap.id f.hom.toLinearMap`, the linear map of `S ⊗ f`.
    fun f ↦ (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := S)
      ((forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)).map
        ((forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R)).map f))).trans
      (congrArg (fun g ↦ _ ≫ ModuleCat.ofHom g)
        (Algebra.TensorProduct.toLinearMap_map (AlgHom.id S S) f.hom).symm)

/-- `extendScalarsModuleIso` sends `s ⊗ a` to `s ⊗ a`. -/
@[simp]
theorem extendScalarsModuleIso_hom_app_tmul (A : CommAlgCat.{w} R) (s : S) (a : A) :
    dsimp% only [Functor.comp_obj, forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((extendScalarsModuleIso.{u, v, w} R S).hom.app A).hom (s ⊗ₜ[R, algebraMap R S] a) =
        s ⊗ₜ[R] a) := by
  simp only [extendScalarsModuleIso, NatIso.ofComponents_hom_app]
  exact ModuleCat.extendScalarsAlgebraMapIso_hom_tmul
    ((forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)).obj
      ((forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R)).obj A)) s a

/-- The inverse of `extendScalarsModuleIso` sends `s ⊗ a` to `s ⊗ a`. -/
@[simp]
theorem extendScalarsModuleIso_inv_app_tmul (A : CommAlgCat.{w} R) (s : S) (a : A) :
    dsimp% only [Functor.comp_obj, forget₂_algCat_obj, AlgCat.forget₂_module_obj]
      (((extendScalarsModuleIso.{u, v, w} R S).inv.app A).hom (s ⊗ₜ[R] a) =
        s ⊗ₜ[R, algebraMap R S] a) := by
  simp only [extendScalarsModuleIso, NatIso.ofComponents_inv_app]
  exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul
    ((forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)).obj
      ((forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R)).obj A)) s a

end CommAlgCat
