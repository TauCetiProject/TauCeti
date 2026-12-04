/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Cancellation

/-!
# Faithfulness of the mixed ordinal interpretations

The finite-ordinal interpretations `botOrdinal` and `topOrdinal` detect equality
of all cells in the two mixed hom-categories of the walking adjunction. Thus
an equality between such cells can be proved using `Functor.map_injective`
after interpreting it as an equality of endpoint-preserving ordinal maps.

For bottom-preserving maps, append `g` and use the faithful positive ordinal
interpretation. Faithfulness of this whiskering then detects the original
mixed cells. Reversing cells and taking finite-order adjoints transfers the
result to the top-preserving interpretation. Neither argument assumes a
realization of mixed ordinal maps as cells.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Mathlib's cancellation of faithful functors and the strict top/bottom
duality, rather than introducing a new normal form for mixed cells.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory

/-- Equal bottom-preserving ordinal maps come from equal mixed cells. -/
instance : botOrdinal.Faithful :=
  Functor.Faithful.of_comp_eq postcomp_g_comp_plusOrdinal.symm

/-- Equal top-preserving ordinal maps come from equal mixed cells. Reversal
and finite-order adjoints both detect equality. -/
instance : topOrdinal.Faithful where
  map_injective {p q} {α β} h := by
    let : botPreservingToTopPreservingOp.Faithful :=
      Functor.Faithful.of_comp_eq
        botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving
    rw [topOrdinal_map, topOrdinal_map] at h
    have hb : botOrdinal.map (dualCell α) = botOrdinal.map (dualCell β) := by
      apply botPreservingToTopPreservingOp.map_injective
      exact Quiver.Hom.unop_inj h
    apply (dualHom minus plus).map_injective
    rw [dualHom_map, dualHom_map, botOrdinal.map_injective hb]

end TauCeti.WalkingAdjunction
