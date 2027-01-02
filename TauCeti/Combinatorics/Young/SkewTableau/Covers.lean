/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Combinatorics.Young.SkewTableau.Basic

import TauCeti.Order.Grade

/-!
# Covers between the split shapes of a skew tableau

The split shape of a semistandard skew tableau at a cutoff `j`,
`TauCeti.SkewSemistandardYoungTableau.splitShape`, consists of the inner diagram and the cells with
entry below `j`. The split shapes at `j` and `j + 1` differ by the cells with entry `j`. So the
second one covers the first one in Young's lattice exactly when the letter `j` occurs once.

For example, the split shapes of the tableau with rows `0 0` and `1` are `∅, (2), (2,1)`. The step
from `∅` to `(2)` adds the two cells with entry `0` and is not a cover, and the step from `(2)` to
`(2,1)` is one.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.splitShape_covBy_succ_iff`: consecutive split shapes are
  related by a cover exactly when the letter between them occurs once.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open YoungDiagram

variable {inner outer : YoungDiagram} (T : SkewSemistandardYoungTableau inner outer) {j : ℕ}

/-- The split shape at `j + 1` covers the split shape at `j` in Young's lattice exactly when the
letter `j` occurs once. -/
@[simp]
theorem splitShape_covBy_succ_iff : T.splitShape j ⋖ T.splitShape (j + 1) ↔ T.content j = 1 := by
  rw [(T.monotone_splitShape (Nat.le_add_right j 1)).covBy_iff_grade_eq_add_one, grade_eq_card,
    grade_eq_card, card_splitShape_succ, Nat.add_left_cancel_iff]

end TauCeti.SkewSemistandardYoungTableau
