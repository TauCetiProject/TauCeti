/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.DistinctPairs
public import Mathlib.Logic.Equiv.Prod

/-!
# The two ordered pairs of distinct elements of `Fin 2`

For `n = 2` the difference index of `TauCeti.finDistinctPairsEquiv` carries no information, so the
source alone enumerates the pairs. This enumerates the roots of a root datum of type `A₁`.

## Main definitions

* `TauCeti.finTwoDistinctPairsEquiv`: the two pairs of distinct elements of `Fin 2`, by their
  source.
-/

public section

namespace TauCeti

/-- The two ordered pairs of distinct elements of `Fin 2`, by their source: `a ↦ (a, a + 1)`. This
is `finDistinctPairsEquiv 2`, whose difference index carries no information. -/
def finTwoDistinctPairsEquiv : Fin 2 ≃ {p : Fin 2 × Fin 2 // p.1 ≠ p.2} :=
  (Equiv.uniqueProd (Fin 2) (Fin 1)).symm.trans (finDistinctPairsEquiv 2).symm

/-- The pair with the source `a` is `(a, a + 1)`. -/
@[simp]
theorem finTwoDistinctPairsEquiv_apply_coe (a : Fin 2) :
    (finTwoDistinctPairsEquiv a : Fin 2 × Fin 2) = (a, a + 1) :=
  finDistinctPairsEquiv_symm_apply_coe (n := 2) (0, a)

end TauCeti
