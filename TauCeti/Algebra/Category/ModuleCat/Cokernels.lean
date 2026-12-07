/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cokernels under functors from modules

Let `f : M ⟶ N` and `π : N ⟶ P` be morphisms of modules such that `f`, `π` is exact and `π` is
surjective, so that `P` is a cokernel of `f`. A functor `F` out of `ModuleCat R` preserving the
cokernel of `f` then identifies `F.obj P` with the cokernel of `F.map f`, compatibly with the
quotient maps.

## Main results

* `CategoryTheory.Functor.mapIsoCokernelOfExact`: the isomorphism `F.obj P ≅ cokernel (F.map f)`.
* `CategoryTheory.Functor.map_comp_mapIsoCokernelOfExact_hom`: it carries `F.map π` to
  `cokernel.π (F.map f)`.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits

universe v u

variable {R : Type u} [Ring R] {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- If `f` and a surjection `π` form an exact sequence of modules, a functor preserving the
cokernel of `f` identifies the image of the target of `π` with the cokernel of the image of `f`. -/
def mapIsoCokernelOfExact (F : ModuleCat.{v} R ⥤ C) [F.PreservesZeroMorphisms]
    {M N P : ModuleCat.{v} R} {f : M ⟶ N} {π : N ⟶ P} (hfπ : Function.Exact f.hom π.hom)
    (hπ : Function.Surjective π.hom) [PreservesColimit (parallelPair f 0) F] :
    F.obj P ≅ cokernel (F.map f) :=
  F.mapIso ((cokernelIsCokernel f).coconePointUniqueUpToIso
      (ModuleCat.isColimitCokernelCofork f π hfπ hπ)).symm ≪≫
    PreservesCokernel.iso F f

/-- The identification `mapIsoCokernelOfExact` carries `F.map π` to the quotient map of the
cokernel of `F.map f`. -/
@[reassoc]
theorem map_comp_mapIsoCokernelOfExact_hom (F : ModuleCat.{v} R ⥤ C) [F.PreservesZeroMorphisms]
    {M N P : ModuleCat.{v} R} {f : M ⟶ N} {π : N ⟶ P} (hfπ : Function.Exact f.hom π.hom)
    (hπ : Function.Surjective π.hom) [PreservesColimit (parallelPair f 0) F] :
    F.map π ≫ (F.mapIsoCokernelOfExact hfπ hπ).hom = cokernel.π (F.map f) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_inv (cokernelIsCokernel _)
    (ModuleCat.isColimitCokernelCofork f π hfπ hπ) WalkingParallelPair.one
  simp only [Cofork.app_one_eq_π, CokernelCofork.π_ofπ, Cofork.π_ofπ] at h
  rw [mapIsoCokernelOfExact, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    ← Functor.map_comp, h, PreservesCokernel.π_iso_hom]

end CategoryTheory.Functor
