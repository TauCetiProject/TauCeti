/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import TauCeti.CategoryTheory.Monad.KleisliComparison

/-!
# Bottom-preserving simplex maps as Kleisli maps

The category of bottom-preserving simplex maps is isomorphic to the Kleisli
category of the monad adjoining a bottom vertex to an augmented ordinal. The
ordinal with `n` elements corresponds to `[n]`, and a Kleisli map is extended
by a new least vertex sent to zero. Conversely, restrict a bottom-preserving
map to the old vertices. These operations preserve composition and give strict
inverse functors, including at the empty augmented ordinal.

This is the finite-ordinal counterpart of the Kleisli description of the mixed
hom-category of the walking adjunction.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

open CategoryTheory Simplicial

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- The bottom-preserving simplex category is the Kleisli category of adjoining
a bottom vertex, with strict inverse functor laws. Its object map is exposed
so the finite vertex types of its maps compute. -/
@[expose]
def botKleisliIso : IsoCat (Kleisli adjoinBotAdjunction.toMonad) BotPreserving :=
  adjoinBotAdjunction.kleisliIso adjoinBot_obj_bijective

@[simp]
theorem botKleisliIso_functor :
    botKleisliIso.functor = adjoinBotAdjunction.kleisliComparison :=
  Adjunction.kleisliIso_functor _ _

/-- A Kleisli map acts on old vertices by its underlying augmented ordinal map. -/
@[simp]
theorem botKleisliIso_functor_map_succ {X Y : Kleisli adjoinBotAdjunction.toMonad}
    (α : X ⟶ Y) (i : Fin X.of.card) :
    (botKleisliIso.functor.map α).hom.toOrderHom i.succ = toOrderHom α.of i := by
  have hmap : botKleisliIso.functor.map α =
      adjoinBotAdjunction.kleisliComparison.map α :=
    eq_of_heq (Functor.hcongr_hom botKleisliIso_functor α)
  rw [hmap, Adjunction.kleisliComparison_map]
  exact adjoinBotAdjunction_homEquiv_symm_apply_succ X.of (adjoinBot.obj Y.of) α.of i

/-- The inverse at `[n]` is the augmented ordinal with `n` elements. -/
@[simp]
theorem botKleisliIso_inverse_obj_mk (n : ℕ) :
    botKleisliIso.inverse.obj (BotPreserving.mk n) = Kleisli.mk _ (ofCard n) := by
  simpa only [botKleisliIso, adjoinBot_obj, card_ofCard] using
    adjoinBotAdjunction.kleisliIso_inverse_obj_obj adjoinBot_obj_bijective (ofCard n)

/-- After identifying the inverse objects, the inverse comparison restricts a
bottom-preserving map to the old vertices. Use this equation explicitly before
simplifying Kleisli composition, which expands the endpoint transports. -/
theorem botKleisliIso_inverse_map_apply
    {X Y : AugmentedSimplexCategory} (α : adjoinBot.obj X ⟶ adjoinBot.obj Y)
    (i : Fin X.card) :
    toOrderHom
      ((eqToHom (adjoinBotAdjunction.kleisliIso_inverse_obj_obj
            adjoinBot_obj_bijective X).symm ≫ botKleisliIso.inverse.map α ≫
          eqToHom (adjoinBotAdjunction.kleisliIso_inverse_obj_obj
            adjoinBot_obj_bijective Y) :
        Kleisli.mk adjoinBotAdjunction.toMonad X ⟶ Kleisli.mk _ Y).of) i =
      α.hom.toOrderHom i.succ := by
  simp only [botKleisliIso, Adjunction.kleisliIso_inverse_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact adjoinBotAdjunction_homEquiv_apply X (adjoinBot.obj Y) α i

end TauCeti.AugmentedSimplexCategory
