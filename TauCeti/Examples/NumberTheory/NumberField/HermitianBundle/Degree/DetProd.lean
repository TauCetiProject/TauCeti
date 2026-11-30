/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.DetProd

/-!
# Checks for the degree of the determinant of an orthogonal sum

* The degree of the determinant of `E ⊕ E` is twice the degree of the determinant of `E`.
* The degree of the determinant of an orthogonal sum does not depend on the order of the
  summands, and is additive over three summands.
-/

public section

namespace TauCeti.Examples.HermitianDetProdDegree

open TauCeti HermitianBundle

variable {K : Type*} [Field K] [NumberField K]

/-- The determinant of `E ⊕ E` has twice the degree of the determinant of `E`. -/
example (E : HermitianBundle K) :
    (E.prod E).det.metric.lineDegree = 2 * E.det.metric.lineDegree := by
  rw [lineDegree_det_prod, two_mul]

/-- The degree of the determinant of a sum does not depend on the order of the summands. -/
example (E F : HermitianBundle K) :
    (E.prod F).det.metric.lineDegree = (F.prod E).det.metric.lineDegree := by
  rw [lineDegree_det_prod, lineDegree_det_prod, add_comm]

/-- Additivity over three summands. -/
example (E F G : HermitianBundle K) :
    ((E.prod F).prod G).det.metric.lineDegree =
      E.det.metric.lineDegree + F.det.metric.lineDegree + G.det.metric.lineDegree := by
  rw [lineDegree_det_prod, lineDegree_det_prod]

end TauCeti.Examples.HermitianDetProdDegree
