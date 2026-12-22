/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Tensor
public import TauCeti.CategoryTheory.Monoidal.Mod.Closed
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Internal homs out of free modules

Internal linear maps out of a free module agree with maps out of its generating object. The
comparison is characterized by restriction to the free generators, and is natural in them. It uses
the free-module adjunction `TauCeti.freeModAdjunction`, the internal-hom adjunctions, and Mathlib's
uniqueness isomorphisms for adjoints. The corresponding comparisons for tensor products with a free
module, which need no closedness, are in `TauCeti.CategoryTheory.Monoidal.Mod.Free.Tensor`.
-/

public section

universe v u

namespace CategoryTheory.Mod

open MonoidalCategory BraidedCategory MonObj MonoidalClosed Limits
open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

variable [MonoidalClosed C] [HasEqualizers C]

/-- Internal linear maps from a free module are all maps from its generating object. -/
noncomputable def ihomFreeIso (V : C) :
    Mod.ihom ((freeMod A).obj V) ≅ Mod.forget A ⋙ CategoryTheory.ihom V :=
  (ihomAdjunction ((freeMod A).obj V)).rightAdjointUniq
    (((CategoryTheory.ihom.adjunction V).comp (freeModAdjunction A)).ofNatIsoLeft
      (tensorLeftFreeIso (A := A) V).symm)

/-- The free internal-hom comparison restricts an `A`-linear map to its generators. -/
lemma ihomFreeIso_hom_app (V : C) (N : Mod C A) :
    (ihomFreeIso (A := A) V).hom.app N =
      ihomι ((freeMod A).obj V) N ≫ (MonoidalClosed.pre (freeModι A V)).app N.X := by
  let adj := ((CategoryTheory.ihom.adjunction V).comp (freeModAdjunction A)).ofNatIsoLeft
    (tensorLeftFreeIso (A := A) V).symm
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (ihomAdjunction ((freeMod A).obj V)) adj N
  have h' : (ihomFreeIso (A := A) V).hom.app N =
      (CategoryTheory.ihom.adjunction V).homEquiv _ _
        (freeModHomEquiv A _ N ((tensorLeftFreeIso (A := A) V).inv.app _ ≫
          (ihomAdjunction ((freeMod A).obj V)).counit.app N)) := by
    have hh := congrArg (adj.homEquiv ((Mod.ihom ((freeMod A).obj V)).obj N) N) h
    rw [Equiv.apply_symm_apply] at hh
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv] at hh
    simp only [freeModAdjunction_homEquiv] at hh
    exact hh
  calc
    _ = (CategoryTheory.ihom.adjunction V).homEquiv _ _
        (freeModHomEquiv A _ N ((tensorLeftFreeIso (A := A) V).inv.app _ ≫
          (ihomAdjunction ((freeMod A).obj V)).counit.app N)) := h'
    _ = _ := by
      rw [freeModHomEquiv_apply]
      simp only [comp_hom', tensorLeftFreeIso_inv_app_hom,
        ihomAdjunction_counit_app_hom, curriedTensor_obj_obj]
      rw [← Category.assoc, freeModι_tensor, homEquiv_apply_eq,
        ← curry_pre_app, curry_uncurry]

variable [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- Restriction from free-module maps commutes with precomposition on generators. -/
@[reassoc]
lemma ihomFreeIso_hom_naturality_left {V W : C} (f : V ⟶ W) (N : Mod C A) :
    ((MonoidalClosed.pre ((freeMod A).map f)).app N).hom ≫
        (ihomFreeIso (A := A) V).hom.app N =
      (ihomFreeIso (A := A) W).hom.app N ≫ (MonoidalClosed.pre f).app N.X := by
  let p : (internalHom ((freeMod A).obj W)).obj N ⟶
      (internalHom ((freeMod A).obj V)).obj N := (MonoidalClosed.pre ((freeMod A).map f)).app N
  let cV : (Mod.ihom ((freeMod A).obj V)).obj N ⟶ (CategoryTheory.ihom V).obj N.X :=
    (ihomFreeIso (A := A) V).hom.app N
  let cW : (Mod.ihom ((freeMod A).obj W)).obj N ⟶ (CategoryTheory.ihom W).obj N.X :=
    (ihomFreeIso (A := A) W).hom.app N
  have hcV : cV = ihomι ((freeMod A).obj V) N ≫
      (MonoidalClosed.pre (freeModι A V)).app N.X := ihomFreeIso_hom_app V N
  have hcW : cW = ihomι ((freeMod A).obj W) N ≫
      (MonoidalClosed.pre (freeModι A W)).app N.X := ihomFreeIso_hom_app W N
  have hp : p.hom ≫ ihomι ((freeMod A).obj V) N =
      ihomι ((freeMod A).obj W) N ≫
        (MonoidalClosed.pre ((freeMod A).map f).hom).app N.X :=
    pre_app_hom_comp_ihomι ((freeMod A).map f) N
  -- Name the ambient carriers before composing module and base internal homs.
  change p.hom ≫ cV = cW ≫ _
  rw [hcV, hcW, ← Category.assoc, hp, Category.assoc, Category.assoc]
  have h := congrArg (fun g ↦ (MonoidalClosed.pre g).app N.X) (freeModι_naturality A f)
  rw [pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app] at h
  exact congrArg (fun g ↦ ihomι ((freeMod A).obj W) N ≫ g) h.symm

end CategoryTheory.Mod
