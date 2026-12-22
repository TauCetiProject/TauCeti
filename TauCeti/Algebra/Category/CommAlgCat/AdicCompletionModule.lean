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
  `CommAlgCat.completedExtendScalars R S I hI`.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace CommAlgCat

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (hI : I.FG)

/-- The underlying `S`-module of the completed base change `(S ⊗[R] A)^` of an `R`-algebra `A` is
the module-level `I.map (algebraMap R S)`-adic completion of the base change of the underlying
`R`-module of `A`, naturally in `A`. -/
noncomputable def completedExtendScalarsModuleIso :
    forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R) ⋙
        ModuleCat.extendScalars (algebraMap R S) ⋙
        ModuleCat.adicCompletion (I.map (algebraMap R S)) ≅
      completedExtendScalars.{u, u, u} R S I hI ⋙ ObjectProperty.ι _ ⋙
        forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙ forget₂ (AlgCat.{u} S) (ModuleCat.{u} S) :=
  NatIso.ofComponents
    (fun A ↦ (ModuleCat.adicCompletion _).mapIso (ModuleCat.extendScalarsAlgebraMapIso _) ≪≫
      (AdicCompletion.mapAlgebraMapLinearEquiv _ ((extendScalars R S).obj A)
        ((extendScalars R S).obj A)).toModuleIso)
    fun {A B} f ↦ by
      -- Move the base change of `f` across `extendScalarsAlgebraMapIso` inside the completion,
      -- then compare the module and algebra completions of `S ⊗ f`.
      have hφ := congrArg ModuleCat.Hom.hom
        (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := S)
          ((forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)).map
            ((forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R)).map f)))
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.restrictScalars_apply,
        LinearEquiv.toModuleIso_hom]
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hφ
      rw [AdicCompletion.map_comp_apply, hφ, ← AdicCompletion.map_comp_apply]
      -- `LinearMap.baseChange S` of the underlying linear map of `f` is by definition
      -- `AlgebraTensorModule.map LinearMap.id f.hom.toLinearMap`, the linear map of `S ⊗ f`.
      have hb : LinearMap.baseChange S ((forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)).map
          ((forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R)).map f)).hom =
          (Algebra.TensorProduct.map (AlgHom.id S S) f.hom).toLinearMap :=
        (Algebra.TensorProduct.toLinearMap_map (AlgHom.id S S) f.hom).symm
      rw [hb]
      -- The remaining right side is `mapₐ` of the same algebra map, up to unfolding the functors.
      exact (AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom _
        (Algebra.TensorProduct.map (AlgHom.id S S) f.hom) (x := _)).trans rfl

end CommAlgCat
