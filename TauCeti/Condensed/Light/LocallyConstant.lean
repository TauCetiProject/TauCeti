/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Module
public import TauCeti.Condensed.Light.Free

/-!
# Sections of locally constant light condensed modules

The section comparison identifies the section module of the locally constant realization
with locally constant functions. Restriction is precomposition and coefficient maps act pointwise.
In particular the locally constant realization is an additive functor. Maps from the free light
condensed module `R[S]` to the locally constant realization of `M` are the locally constant
functions `S → M` (`LightProfinite.freeModuleHomLocallyConstantEquiv`).
-/

public section

open CategoryTheory Limits Opposite LightCondensed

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

namespace LightProfinite

variable {R : Type u} [Ring R]

/-- Maps from the free light condensed module on `S` to the locally constant realization of `M`
are the locally constant functions from `S` to `M`. -/
noncomputable def freeModuleHomLocallyConstantEquiv (S : LightProfinite.{u}) (M : ModuleCat.{u} R) :
    ((free R).obj S.toCondensed ⟶ (LightCondMod.LocallyConstant.functor R).obj M) ≃+
      LocallyConstant S M :=
  S.freeModuleHomEquiv.trans (M.lightLocallyConstantSectionsEquiv S).toAddEquiv

variable {M : ModuleCat.{u} R}

lemma freeModuleHomLocallyConstantEquiv_apply {S : LightProfinite.{u}}
    (f : (free R).obj S.toCondensed ⟶ (LightCondMod.LocallyConstant.functor R).obj M) :
    S.freeModuleHomLocallyConstantEquiv M f =
      M.lightLocallyConstantSectionsEquiv S (S.freeModuleHomEquiv f) :=
  (rfl)

/-- Precomposing with the free map induced by `h : S ⟶ T` precomposes the locally constant
function with `h`. -/
@[simp]
lemma freeModuleHomLocallyConstantEquiv_comp {S T : LightProfinite.{u}} (h : S ⟶ T)
    (f : (free R).obj T.toCondensed ⟶ (LightCondMod.LocallyConstant.functor R).obj M) (x : S) :
    S.freeModuleHomLocallyConstantEquiv M
        ((free R).map (lightProfiniteToLightCondSet.map h) ≫ f) x =
      T.freeModuleHomLocallyConstantEquiv M f (h x) := by
  rw [freeModuleHomLocallyConstantEquiv_apply, freeModuleHomEquiv_comp,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_apply, freeModuleHomLocallyConstantEquiv_apply]

/-- Postcomposing with the realization of a module map `φ` applies `φ` pointwise. -/
@[simp]
lemma freeModuleHomLocallyConstantEquiv_postcomp {S : LightProfinite.{u}} {N : ModuleCat.{u} R}
    (f : (free R).obj S.toCondensed ⟶ (LightCondMod.LocallyConstant.functor R).obj M)
    (φ : M ⟶ N) (x : S) :
    S.freeModuleHomLocallyConstantEquiv N (f ≫ (LightCondMod.LocallyConstant.functor R).map φ) x =
      φ (S.freeModuleHomLocallyConstantEquiv M f x) := by
  rw [freeModuleHomLocallyConstantEquiv_apply, freeModuleHomEquiv_postcomp,
    ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply,
    freeModuleHomLocallyConstantEquiv_apply]

/-- Maps from a free light condensed module to a product of locally constant realizations are
determined by the values of their coordinates. -/
lemma freeModuleHom_pi_ext {ι : Type*} {N : ι → ModuleCat.{u} R}
    [HasProduct fun i ↦ (LightCondMod.LocallyConstant.functor R).obj (N i)] {S : LightProfinite.{u}}
    {f g : (free R).obj S.toCondensed ⟶
      ∏ᶜ fun i ↦ (LightCondMod.LocallyConstant.functor R).obj (N i)}
    (h : ∀ i x, S.freeModuleHomLocallyConstantEquiv (N i) (f ≫ Pi.π _ i) x =
      S.freeModuleHomLocallyConstantEquiv (N i) (g ≫ Pi.π _ i) x) : f = g :=
  Pi.hom_ext _ _ fun i ↦ (S.freeModuleHomLocallyConstantEquiv (N i)).injective
    (LocallyConstant.ext (h i))

end LightProfinite

/-- The locally constant realization of modules is additive, being isomorphic to the constant
sheaf functor. -/
instance LightCondMod.LocallyConstant.additive_functor (R : Type u) [Ring R] :
    (LightCondMod.LocallyConstant.functor R).Additive :=
  have : (LightCondensed.discrete (ModuleCat.{u} R)).Additive :=
    inferInstanceAs (constantSheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R)).Additive
  Functor.additive_of_iso (LightCondMod.LocallyConstant.functorIsoDiscrete R).symm
