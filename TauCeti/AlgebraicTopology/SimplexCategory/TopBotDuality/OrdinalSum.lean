/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.OrdinalSum
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction

/-!
# Galois adjoints of ordinal sums

Ordinal sum preserves Galois connections between finite ordinals. Consequently,
taking right adjoints of bottom-preserving maps, or left adjoints of
top-preserving maps, commutes with ordinal sum without reversing its factors.
These laws compare horizontal composition through the top/bottom duality in
the finite-ordinal models of the walking adjunction.

The ordinal sum is Robin Carlier's monoidal structure in Mathlib. The adjoints
and their uniqueness are supplied by `OrderHom.rightAdjoint` and
`OrderHom.leftAdjoint`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.AugmentedSimplexCategory

/-- Taking right adjoints of a sum of bottom-preserving maps gives the sum of
their top-preserving right adjoints, in the same block order. -/
@[simp]
theorem botPreservingToTopPreservingOp_map_ordinalSum
    {X Y A B : BotPreserving} (f : X ⟶ Y) (g : A ⟶ B) :
    (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map (X := (X, forgetBot.obj A))
        (Y := (Y, forgetBot.obj B)) (f, forgetBot.map g))).unop =
      TopPreserving.ordinalSum.map
        (X := (forgetBot.obj Y, (botPreservingToTopPreservingOp.obj B).unop))
        (Y := (forgetBot.obj X, (botPreservingToTopPreservingOp.obj A).unop))
        ((botPreservingToTopPreservingOp.map f).unop.hom,
          (botPreservingToTopPreservingOp.map g).unop) := by
  apply TopPreserving.hom_ext'
  rw [botPreservingToTopPreservingOp_map_toOrderHom]
  apply OrderHom.rightAdjoint_eq_of_galoisConnection
  -- Reduce the wide-subcategory endpoints before applying the ordinal-sum formulas.
  erw [BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_of,
    TopPreserving.ordinalSum_map_hom, ordinalSumLeft_map_of]
  exact galoisConnection_tensorHomOf
    (f' := Hom.mk (f.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero f)))
    (g' := Hom.mk (g.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero g)))
    (f.hom.toOrderHom.galoisConnection_rightAdjoint (BotPreserving.hom_toOrderHom_zero f))
    (g.hom.toOrderHom.galoisConnection_rightAdjoint (BotPreserving.hom_toOrderHom_zero g))

/-- Taking left adjoints of a sum of top-preserving maps gives the sum of
their bottom-preserving left adjoints, in the same block order. -/
@[simp]
theorem topPreservingOpToBotPreserving_map_ordinalSum
    {X Y A B : TopPreserving} (f : X ⟶ Y) (g : A ⟶ B) :
    topPreservingOpToBotPreserving.map
      (TopPreserving.ordinalSum.map (X := (inclusion.obj X.obj, A))
        (Y := (inclusion.obj Y.obj, B)) (f.hom, g)).op =
      BotPreserving.ordinalSum.map
        (X := (topPreservingOpToBotPreserving.obj (Opposite.op Y), inclusion.obj B.obj))
        (Y := (topPreservingOpToBotPreserving.obj (Opposite.op X), inclusion.obj A.obj))
        (topPreservingOpToBotPreserving.map f.op,
          forgetBot.map (topPreservingOpToBotPreserving.map g.op)) := by
  apply BotPreserving.hom_ext'
  rw [topPreservingOpToBotPreserving_map_toOrderHom]
  apply OrderHom.leftAdjoint_eq_of_galoisConnection
  -- Reduce the wide-subcategory endpoints before applying the ordinal-sum formulas.
  erw [Quiver.Hom.unop_op, TopPreserving.ordinalSum_map_hom, ordinalSumLeft_map_of,
    BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_of]
  exact galoisConnection_tensorHomOf
    (f := Hom.mk (f.hom.toOrderHom.leftAdjoint (TopPreserving.hom_toOrderHom_last f)))
    (g := Hom.mk (g.hom.toOrderHom.leftAdjoint (TopPreserving.hom_toOrderHom_last g)))
    (f.hom.toOrderHom.galoisConnection_leftAdjoint (TopPreserving.hom_toOrderHom_last f))
    (g.hom.toOrderHom.galoisConnection_leftAdjoint (TopPreserving.hom_toOrderHom_last g))

end TauCeti.SimplexCategory
