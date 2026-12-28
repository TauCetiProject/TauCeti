/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Dimensions of subquotients of nested submodules

For submodules `Q ≤ P` of a module over a division ring with `P` finite-dimensional, the
subquotient `P / Q` and `Q` have dimensions adding up to that of `P`. The ambient module can be
infinite-dimensional, and no complement of `Q` in `P` is chosen.

Modified port of `VOA/Maintained/Foundations/Core/FiniteAssociatedGraded.lean` in
`jcguu95/Lean_VOA`, commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, where the subquotient is
called the exact layer of the inclusion `Q ≤ P`. The Leonardo Rastelli copyright and Apache 2.0
license are retained. The source project and accompanying book disclose assistance from Claude
(Anthropic). This port is by J. C. Guu, aided by Muse Spark and Codex; Claude also assisted.

## Main results

* `Submodule.finrank_subquotient_add_finrank`: `dim (P / Q) + dim Q = dim P` for `Q ≤ P`.

## References

* Fedor Popov and Leonardo Rastelli, with Claude (Anthropic), *Vertex Operator Algebras in Lean*,
  release v1.1 (2026-11-17), Chapter 11, Section 11.2, Definition 11.5, printed page 498 /
  PDF page 544.
-/

public section

namespace Submodule

open Module (finrank)

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Rank additivity for nested submodules**: for `Q ≤ P` with `P` finite-dimensional, the
dimensions of the subquotient `P / Q` and of `Q` add up to the dimension of `P`. -/
theorem finrank_subquotient_add_finrank {P Q : Submodule K V} (h : Q ≤ P)
    [FiniteDimensional K P] :
    finrank K (P.Subquotient Q) + finrank K Q = finrank K P := by
  rw [← (comapSubtypeEquivOfLe h).finrank_eq]
  exact (Q.comap P.subtype).finrank_quotient_add_finrank

end Submodule
