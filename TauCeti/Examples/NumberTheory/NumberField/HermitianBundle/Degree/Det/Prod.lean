/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Prod

/-!
# Checks for the degree of an orthogonal sum

* The degree of `E ⊕ E` is twice the degree of `E`.
* The degree of an orthogonal sum does not depend on the order of the summands, and is additive
  over three summands.
-/

public section

namespace TauCeti.Examples.HermitianDetProdDegree

open TauCeti HermitianBundle

variable {K : Type*} [Field K] [NumberField K]

/-- `E ⊕ E` has twice the degree of `E`. -/
example (E : HermitianBundle K) : (E.prod E).degree = 2 * E.degree := by
  rw [degree_prod, two_mul]

/-- The degree of a sum does not depend on the order of the summands. -/
example (E F : HermitianBundle K) : (E.prod F).degree = (F.prod E).degree := by
  rw [degree_prod, degree_prod, add_comm]

/-- Additivity over three summands, by `simp`. -/
example (E F G : HermitianBundle K) :
    ((E.prod F).prod G).degree = E.degree + F.degree + G.degree := by
  simp

end TauCeti.Examples.HermitianDetProdDegree
