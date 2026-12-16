/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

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
  obtain ⟨y, hy⟩ : ∃ y, g.hom.hom y ≠ 0 := by
    by_contra! h
    exact hg (hom_ext (LinearMap.ext h))
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_toSpanSingleton D hy)
  refine ⟨ofHom (LinearMap.toSpanSingleton D Y y), ofHom p, hom_ext ?_⟩
  -- Unbundle the composite to rewrite the image of the chosen vector as a span map.
  change p.comp (g.hom.hom.comp (LinearMap.toSpanSingleton D Y y)) = LinearMap.id
  rwa [LinearMap.comp_toSpanSingleton]

end FGModuleCat
