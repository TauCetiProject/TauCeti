/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Irreducible

/-!
# Residual closed subschemes

Let `X` be a scheme and `I` an ideal sheaf on `X`. The colon ideal sheaf `(0 : I)` defines the
closed subscheme residual to `V(I)` in `X`. If `X` is reduced, the residual subscheme is the closure
of the complement of `V(I)`, with its reduced structure (`Scheme.IdealSheafData.bot_colon`). So two
closed subsets `Z` and `W` of a reduced scheme with `W = closure Zᶜ` and `Z = closure Wᶜ` have
ideals each of which is the residual of the other. The standard example is an irreducible component
`Z` of a reduced Noetherian scheme: here `closure Zᶜ` is the union of the other irreducible
components (`Set.Finite.closure_compl_of_mem_irreducibleComponents`).

## Main results

* `TauCeti.AlgebraicGeometry.bot_colon_vanishingIdeal_closure_compl_of_mem_irreducibleComponents`:
  on a reduced locally Noetherian scheme, an irreducible component is residual to the closure of its
  complement.

## References

* The Stacks Project, Section 53.23,
  [Tag 0E3G](https://stacks.math.columbia.edu/tag/0E3G), where the closure of the complement of an
  irreducible component of a nodal curve is used in contracting it.
-/

public section

open TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Let `Z` be an irreducible component of a reduced locally Noetherian scheme. Then `Z` is in turn
residual to the closure of its complement. By `TopologicalSpace.Closeds.bot_colon_vanishingIdeal`
this closure is residual to `Z`, so the two form a pair of closed subschemes residual to each
other. -/
theorem bot_colon_vanishingIdeal_closure_compl_of_mem_irreducibleComponents [IsReduced X]
    [IsLocallyNoetherian X] {Z : Closeds X} (hZ : (Z : Set X) ∈ irreducibleComponents X) :
    (⊥ : X.IdealSheafData).colon (vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)) =
      vanishingIdeal Z := by
  rw [Set.bot_colon_vanishingIdeal_closure_compl]
  refine congrArg _ (Closeds.ext ?_)
  rw [Closeds.coe_closure]
  exact closure_interior_of_mem_irreducibleComponents hZ
    (nonempty_interior_of_mem_irreducibleComponents hZ)

end TauCeti.AlgebraicGeometry
