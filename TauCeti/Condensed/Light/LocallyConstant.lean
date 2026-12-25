/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Module

/-!
# Sections of locally constant light condensed modules

The section comparison identifies the section module of the locally constant realization
with locally constant functions. Restriction is precomposition and coefficient maps act pointwise.
In particular the locally constant realization is an additive functor.
-/

public section

open CategoryTheory Opposite

universe u

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{u} R)

/-- Sections of the locally constant realization, presented as locally constant functions. -/
def lightLocallyConstantSectionsEquiv (S : LightProfinite.{u}) :
    ((LightCondMod.LocallyConstant.functor R).obj M).obj.obj (op S) ≃ₗ[R] LocallyConstant S M :=
  LinearEquiv.refl R _

/-- Restricting a locally constant section evaluates by precomposition. -/
@[simp]
lemma lightLocallyConstantSectionsEquiv_map_apply {S T : LightProfinite.{u}} (f : S ⟶ T)
    (s : ((LightCondMod.LocallyConstant.functor R).obj M).obj.obj (op T)) (x : S) :
    lightLocallyConstantSectionsEquiv M S
      (((LightCondMod.LocallyConstant.functor R).obj M).obj.map f.op s) x =
      lightLocallyConstantSectionsEquiv M T s (f x) := by
  exact CompHausLike.LocallyConstantModule.functor_obj_obj_map_hom_apply_apply R
    (fun _ _ f ↦ (LightProfinite.effectiveEpi_iff_surjective f).mp) M f.op s x

/-- A coefficient-module map acts pointwise under the section comparison. -/
@[simp]
lemma lightLocallyConstantSectionsEquiv_map_app_apply {N : ModuleCat.{u} R} (f : M ⟶ N)
    (S : LightProfinite.{u})
    (s : ((LightCondMod.LocallyConstant.functor R).obj M).obj.obj (op S)) (x : S) :
    lightLocallyConstantSectionsEquiv N S
      (((LightCondMod.LocallyConstant.functor R).map f).hom.app (op S) s) x =
      f (lightLocallyConstantSectionsEquiv M S s x) := by
  exact CompHausLike.LocallyConstantModule.functor_map_hom_app_hom_apply_apply R
    (fun _ _ f ↦ (LightProfinite.effectiveEpi_iff_surjective f).mp) f (op S) s x

end ModuleCat

/-- The locally constant realization of modules is additive: on sections it is postcomposition
of locally constant functions. -/
instance LightCondMod.LocallyConstant.additive_functor (R : Type u) [Ring R] :
    (LightCondMod.LocallyConstant.functor R).Additive := by
  have : (LightCondMod.LocallyConstant.functor R ⋙
      sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat R)).Additive :=
    ⟨fun {_ N _ _} ↦ by
      -- On sections, coefficient maps act pointwise
      -- (`ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply`).
      ext ⟨S⟩ s : 4
      apply (N.lightLocallyConstantSectionsEquiv S).injective
      ext x
      simp⟩
  exact Functor.additive_of_comp_faithful _ (sheafToPresheaf _ _)
