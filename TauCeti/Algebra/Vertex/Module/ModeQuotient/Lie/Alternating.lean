/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Skew.Basic
public import TauCeti.Algebra.CharP.Invertible

/-!
# Alternation of the mode bracket

The quotient bracket is alternating, obtained from skew symmetry by cancelling two
through the rational scalar action of the ambient commutative algebra.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The mode bracket is alternating: `[q, q] = 0` for every class, over a coefficient
ring that is a ℚ-algebra. -/
@[simp]
theorem bracket_self (A : FormalVertexAxioms 𝕜 V) (q : ModeQuotient A) :
    bracket A q q = 0 := by
  let : Module ℚ (ModeQuotient A) := Module.compHom _ (algebraMap ℚ 𝕜)
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  exact TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℚ) (bracket_skew A q q)

end TauCeti.FormalVertexAxioms.ModeQuotient
