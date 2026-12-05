/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Mixed
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Action

/-!
# Mixed right whiskering as endpoint gluing

Right whiskering a positive-to-negative cell by a negative-to-positive path
glues the top ordinal of the path to the bottom ordinal of the cell. The
greatest vertex of the first factor and the least vertex of the second are
shared. The top factor comes first because path composition is diagrammatic.

The comparison identifies the full action functor, its objects, and its maps
with explicit equality transports. It is the right-whiskering component of
horizontal composition from the two mixed hom-categories to positive endopaths.
The path consisting only of the generating right adjoint is included.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the finite-ordinal interpretation of the generating adjunction and
Robin Carlier's ordinal sum in Mathlib through its endpoint-gluing comparison.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory
open TauCeti.SimplexCategory

/-- Every negative-to-positive path acts on bottom-preserving ordinals by
gluing its fixed top ordinal, on both objects and maps. -/
theorem ordinalInterpretation_map_top_eq_gluing (r : minus ⟶ plus) :
    (ordinalInterpretation.map r).toFunctor =
      ((Functor.const BotPreserving).obj (topOrdinal.obj r)).prod' (𝟭 _) ⋙
        EndpointGluing.functor ⋙ AugmentedSimplexCategory.inclusion := by
  obtain ⟨p, hp⟩ := WalkingAdjunctionQuiver.Arrow.g.exists_comp_eq r
  -- The quiver decomposition is the same diagrammatic path composite.
  change g ≫ p = r at hp
  subst r
  rw [ordinalInterpretation_map_g_comp_eq,
    AugmentedSimplexCategory.forgetBot_comp_tensorLeft_eq_gluing, topOrdinal_obj_g_comp]

/-- Concatenating the two mixed paths glues their ordinals, reversing the
diagrammatic order of factors. -/
@[simp]
theorem plusOrdinal_obj_mixed_comp (p : plus ⟶ minus) (r : minus ⟶ plus) :
    plusOrdinal.obj (p ≫ r) = AugmentedSimplexCategory.inclusion.obj
      (EndpointGluing.functor.obj (topOrdinal.obj r, botOrdinal.obj p)) := by
  have h : plusOrdinal.obj (p ≫ r) =
      (ordinalInterpretation.map r).toFunctor.obj (botOrdinal.obj p) := by
    rw [plusOrdinal_obj, ordinalInterpretation.map_comp]
    -- Cat evaluation needs the concrete categories behind the named endpoints.
    erw [Cat.Hom.comp_obj, botOrdinal_obj]
  rw [h, ordinalInterpretation_map_top_eq_gluing]
  simp only [Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj, Functor.id_obj]

/-- Right whiskering fixes the top-preserving factor of endpoint gluing and
applies the bottom-preserving ordinal map to the other factor. -/
theorem plusOrdinal_map_whiskerRight_mixed {p q : plus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ plus) :
    plusOrdinal.map (α ▷ r) =
      eqToHom (plusOrdinal_obj_mixed_comp p r) ≫
        AugmentedSimplexCategory.inclusion.map
          (EndpointGluing.functor.map (𝟙 (topOrdinal.obj r), botOrdinal.map α)) ≫
            eqToHom (plusOrdinal_obj_mixed_comp q r).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [plusOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α r
    (((Functor.const BotPreserving).obj (topOrdinal.obj r)).prod' (𝟭 _) ⋙
      EndpointGluing.functor ⋙ AugmentedSimplexCategory.inclusion)
    (ordinalInterpretation_map_top_eq_gluing r) .star

/-- The ordinal interpretations intertwine postcomposition by any
negative-to-positive path with endpoint gluing by its top ordinal. -/
theorem postcomp_comp_plusOrdinal_mixed (r : minus ⟶ plus) :
    postcomp plus r ⋙ plusOrdinal =
      botOrdinal ⋙
        ((Functor.const BotPreserving).obj (topOrdinal.obj r)).prod' (𝟭 _) ⋙
          EndpointGluing.functor ⋙ AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun p ↦ plusOrdinal_obj_mixed_comp p r) ?_
  intro p q α
  exact plusOrdinal_map_whiskerRight_mixed α r

end TauCeti.WalkingAdjunction
