/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Ideal.Basic
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra

/-!
# Ideals of vertex operator algebras

In a vertex operator algebra the translation operator is the mode `L(-1) = ω₍₀₎` of the conformal
vector. A submodule stable under every mode of every state is therefore stable under translation,
so it is an ideal: the ideals are exactly the mode-stable submodules.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.isIdeal_iff_ncoeff_mem`: a submodule is an ideal if and only
  if it is stable under every mode of every state.
-/

public section

open scoped VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The ideals of a vertex operator algebra are the submodules stable under every mode of every
state. -/
theorem isIdeal_iff_ncoeff_mem (A : VertexOperatorAlgebraAxioms K V) {p : Submodule K V} :
    A.IsIdeal p ↔ ∀ (a : V) (n : ℤ), ∀ x ∈ p, ((A.field a)[[n]]) x ∈ p := by
  rw [FormalVertexAxioms.isIdeal_iff_ncoeff_mem_left_and_translation_mem, and_iff_left_iff_imp]
  intro h x hx
  rw [← A.L_neg_one_eq_translation, A.L_def]
  exact h _ _ x hx

end TauCeti.VertexOperatorAlgebraAxioms
