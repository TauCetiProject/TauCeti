/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

/-!
# Internal-Hom comparisons preserve enriched identities and composition

The internal-Hom comparison of a lax monoidal functor respects the identities and
composition defined by `MonoidalClosed.id` and `MonoidalClosed.comp`. In particular, its
component on internal endomorphisms preserves the unit and multiplication when the source
is equipped with the operations induced by the lax monoidal structure.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal]

/-- The internal-Hom comparison carries the image of the enriched identity to the enriched
identity, using the lax monoidal unit map. -/
@[reassoc]
theorem ε_comp_map_ihom_id_comp_ihomComparison (A : C) [Closed A] [Closed (F.obj A)] :
    ε F ≫ F.map (MonoidalClosed.id A) ≫ (F.ihomComparison A).app A =
      MonoidalClosed.id (F.obj A) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_ihomComparison,
    μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq]
  simp only [MonoidalClosed.id_eq, uncurry_curry, right_unitality]

/-- The internal-Hom comparison carries the image of enriched composition to enriched
composition, using the lax monoidal tensor map. -/
@[reassoc]
theorem μ_comp_map_ihom_comp_comp_ihomComparison (A B E : C)
    [Closed A] [Closed B] [Closed (F.obj A)] [Closed (F.obj B)] :
    μ F ((ihom A).obj B) ((ihom B).obj E) ≫ F.map (MonoidalClosed.comp A B E) ≫
        (F.ihomComparison A).app E =
      ((F.ihomComparison A).app B ⊗ₘ (F.ihomComparison B).app E) ≫
        MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj E) := by
  apply uncurry_injective
  -- Expand the two composites after evaluation and use associativity of the tensor map.
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_ihomComparison,
    μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq, comp_eq, uncurry_curry,
    compTranspose_eq, F.map_comp, associativity_inv_assoc, F.map_comp,
    ← μ_natural_left_assoc]
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]
  dsimp only [Functor.id_obj]
  have hα := associator_inv_naturality_assoc (𝟙 (F.obj A))
    ((F.ihomComparison A).app B) ((F.ihomComparison B).app E)
    ((ihom.ev (F.obj A)).app (F.obj B) ▷ _ ≫ (ihom.ev (F.obj B)).app (F.obj E))
  dsimp only [Functor.comp_obj] at hα
  rw [← id_tensorHom (F.obj A), hα, tensorHom_comp_whiskerRight_assoc,
    id_tensorHom, tensorHom_def_assoc]
  dsimp only [Functor.id_obj]
  simp only [ihomComparison_ev, comp_whiskerRight_assoc]

end CategoryTheory.Functor
