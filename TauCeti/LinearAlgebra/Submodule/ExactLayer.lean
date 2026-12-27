/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exact layers of submodule inclusions

Modified port of `VOA/Maintained/Foundations/Core/FiniteAssociatedGraded.lean` in
`jcguu95/Lean_VOA`, commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
The Leonardo Rastelli copyright and Apache 2.0 license are retained. The source
project and accompanying book disclose assistance from Claude (Anthropic).
This port is by J. C. Guu, aided by Muse Spark and Codex.

For an inclusion `Q ≤ P`, the exact layer is `P` modulo the preimage of `Q` under
`P.subtype`. The inclusion witness records the intended domain; the quotient carrier
itself is independent of that proof. Only `P` must be finite-dimensional for rank
additivity. The ambient module can be infinite-dimensional, and the coefficient
ring can be an arbitrary division ring. No splitting or complement is chosen.

Reference: Fedor Popov and Leonardo Rastelli, with Claude (Anthropic),
*Vertex Operator Algebras in Lean*, release v1.1 (2026-11-17), Chapter 11,
Section 11.2, Definition 11.5, printed page 498 / PDF page 544.
-/

public section

namespace Submodule

open Module (finrank)

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The exact layer of an inclusion `Q ≤ P`, realized as a quotient of `P`. -/
abbrev Layer (P Q : Submodule K V) (_h : Q ≤ P) : Type _ :=
  P ⧸ Q.comap P.subtype

namespace Layer

/-- Rank additivity against the pullback of `Q` inside `P`. -/
theorem finrank_layer_add_finrank_comap (P Q : Submodule K V) (h : Q ≤ P)
    [FiniteDimensional K P] :
    finrank K (Layer P Q h) + finrank K (Q.comap P.subtype) = finrank K P := by
  exact (Q.comap P.subtype).finrank_quotient_add_finrank

/-- Rank additivity for the exact layer of `Q ≤ P`. -/
theorem finrank_layer_add_finrank (P Q : Submodule K V) (h : Q ≤ P)
    [FiniteDimensional K P] :
    finrank K (Layer P Q h) + finrank K Q = finrank K P := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact finrank_layer_add_finrank_comap P Q h

end Layer

end Submodule
