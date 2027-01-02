/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.TrivSqZeroExt.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# The grading of the dual numbers with `ε` in degree `-1`

Let `R` be a commutative semiring. This file grades the dual numbers `R[ε]` by the integers, with
`R` in degree `0` and `ε` in degree `-1`. This is the grading of a trivial square-zero extension
(`TauCeti.trivSqZeroExtGrading`, with `ε` in degree `1`), with its degrees reversed. It is the
cohomological grading of the exterior algebra on one generator of homological degree `1`.

## Main definitions

* `TauCeti.dualNumberNegGrading`: the grading of `R[ε]` with `ε` in degree `-1`, which makes `R[ε]`
  a graded algebra.

## Main results

* `TauCeti.mem_dualNumberNegGrading_iff`: the homogeneous elements, in coordinates.
-/

public section

open DualNumber

namespace TauCeti

variable (R : Type*) [CommSemiring R]

/-- The grading of the dual numbers `R[ε]` with `R` in degree `0` and `ε` in degree `-1`: the
reverse of `TauCeti.trivSqZeroExtGrading` (see `TauCeti.dualNumberNegGrading_apply`). -/
def dualNumberNegGrading : ℤ → Submodule R R[ε] :=
  coarsenGrading (trivSqZeroExtGrading R R R) (-AddMonoidHom.id ℤ)

/-- The dual numbers are a graded algebra with `ε` in degree `-1`. -/
noncomputable instance : GradedAlgebra (dualNumberNegGrading R) :=
  inferInstanceAs (GradedAlgebra (coarsenGrading (trivSqZeroExtGrading R R R)
    (-AddMonoidHom.id ℤ)))

variable {R}

/-- The piece of degree `p` of `dualNumberNegGrading` is the piece of degree `-p` of
`trivSqZeroExtGrading`. -/
theorem dualNumberNegGrading_apply (p : ℤ) :
    dualNumberNegGrading R p = trivSqZeroExtGrading R R R (-p) := by
  simpa [dualNumberNegGrading] using coarsenGrading_apply_of_injective
    (trivSqZeroExtGrading R R R) (f := (-AddMonoidHom.id ℤ : ℤ →+ ℤ)) neg_injective (-p)

/-- A dual number has degree `p` when its constant term vanishes unless `p = 0` and its
`ε`-coefficient vanishes unless `p = -1`. -/
theorem mem_dualNumberNegGrading_iff {p : ℤ} {a : R[ε]} :
    a ∈ dualNumberNegGrading R p ↔ (p ≠ 0 → a.fst = 0) ∧ (p ≠ -1 → a.snd = 0) := by
  rw [dualNumberNegGrading_apply, mem_trivSqZeroExtGrading_iff, neg_ne_zero, Ne, Ne,
    neg_eq_iff_eq_neg]

/-- The generator `ε` has degree `-1`. -/
@[simp]
theorem eps_mem_dualNumberNegGrading : (ε : R[ε]) ∈ dualNumberNegGrading R (-1) := by
  simp [mem_dualNumberNegGrading_iff]

end TauCeti
