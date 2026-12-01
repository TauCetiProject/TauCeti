/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Basic facts about modules and module morphisms

Forgetting scalars sends a scalar multiple of the identity to multiplication by that scalar.

The standard equivalence retains the underlying linear map in the forward direction.
-/

public section

open CategoryTheory

namespace ModuleCat

universe u v

/-- Forgetting a scalar multiple of the identity gives multiplication by that scalar
on the underlying abelian group. -/
theorem forget₂_map_smul_id {R : Type u} [CommRing R] (M : ModuleCat.{v} R) (r : R) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (r • 𝟙 M) = (M.smul r).asHom := by
  ext x
  simp [ModuleCat.smul]

/-- The forward module-to-semimodule functor retains the underlying linear map. -/
@[simp]
theorem equivalenceSemimoduleCat_map_hom {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) : (equivalenceSemimoduleCat.functor.map f).hom = f.hom := (rfl)

end ModuleCat
