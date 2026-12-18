/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
import TauCeti.LinearAlgebra.LinearMap.Factorization

/-!
# Factoring the identity of a line

Over a division ring the one-dimensional space is a retract of the source
and the target of any nonzero map, with the two splittings related by the map.
-/

public section

open CategoryTheory

universe u

namespace FGModuleCat

variable {D : Type u} [DivisionRing D]

/-- The identity on a line factors through any nonzero linear map. -/
theorem exists_comp_eq_id_of_ne_zero {Y Z : FGModuleCat.{u} D} (g : Y ⟶ Z) (hg : g ≠ 0) :
    ∃ (i : of D D ⟶ Y) (p : Z ⟶ of D D), i ≫ g ≫ p = 𝟙 (of D D) := by
  obtain ⟨i, p, hip⟩ := g.hom.hom.exists_comp_eq_id_of_ne_zero (fun h ↦ hg (hom_ext h))
  exact ⟨ofHom i, ofHom p, hom_ext ((LinearMap.comp_assoc _ _ _).trans hip)⟩

end FGModuleCat
