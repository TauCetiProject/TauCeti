/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.AdjunctionTriangles
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Right-module functors on the regular finite module category

This file supplies the right-handed regular model `V ↦ (z ↦ V ⊗ z)` used by the
bimodule-adjunction triangle consumer.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti.AdjunctionTrianglesFGModuleCat

open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxRightLinear

universe u

variable {k : Type u} [CommRing k]

/-- The native right-dual model `V ↦ (z ↦ V ⊗ z)`. -/
@[expose] def rightRegularFunctor (V : FGModuleCat.{u} k) :
    RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k) where
  toFunctor := tensorLeft V
  isAdditive := inferInstance
  isLinear := inferInstance
  rightLinear :=
    { μᵣ := fun n z ↦ (α_ V n z).hom
      μᵣ_naturality_right _ _ f := by intro; ext; simp
      μᵣ_naturality_left _ _ := by ext; simp
      μᵣ_associativity _ _ _ := by ext; simp
      μᵣ_unitality _ := by ext; simp
      δᵣ := fun n z ↦ (α_ V n z).inv
      δᵣ_naturality_right _ _ f := by intro; ext; simp
      δᵣ_naturality_left _ _ := by ext; simp
      δᵣ_associativity _ _ _ := by ext; simp
      δᵣ_unitality_inv _ := by ext; simp
      μᵣ_comp_δᵣ _ _ := Iso.hom_inv_id _
      δᵣ_comp_μᵣ _ _ := Iso.inv_hom_id _ }

end TauCeti.AdjunctionTrianglesFGModuleCat
