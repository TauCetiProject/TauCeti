/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Mod.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional morphisms of modules in an action category

The actual forgetful linear map embeds module morphisms in ambient morphisms.
This establishes only the morphism-space condition of DSPS, arXiv:1406.4204v3,
Definition 1.2 (printed page 3).
-/
public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
namespace CategoryTheory.Mod
variable {K : Type*} [DivisionRing K] {C D : Type*}
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalLeftAction C D]
  [Preadditive D] [Linear K D] (A : C) [MonObj A]
  [(actionLeft D A).Additive] [(actionLeft D A).Linear K]

/-- Module Hom is finite-dimensional when its ambient carrier Hom is. -/
instance homFiniteDimensional (M N : Mod D A)
    [FiniteDimensional K (M.X ⟶ N.X)] : FiniteDimensional K (M ⟶ N) := by
  let F : (M ⟶ N) →ₗ[K] (M.X ⟶ N.X) := (Mod.forget A).mapLinearMap K
  exact FiniteDimensional.of_injective F (by
    intro f g h
    exact Mod.hom_ext _ _ h)
end CategoryTheory.Mod
