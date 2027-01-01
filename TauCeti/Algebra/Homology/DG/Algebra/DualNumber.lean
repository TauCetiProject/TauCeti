/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.TrivSqZeroExt.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# The dual numbers as a differential graded algebra

Let `R` be a commutative ring. The dual numbers `R[ε] = R[ε]/ε²`, with `ε` in cohomological degree
`-1`, that is in homological degree `1`, and with zero differential, form a differential graded
algebra. It is the exterior algebra on one generator of homological degree `1`, the homology
algebra of the circle, and its differential graded modules are the mixed complexes
(`TauCeti.MixedComplex.dgModuleEquivalence`).

The grading is the one of a trivial square-zero extension (`TauCeti.trivSqZeroExtGrading`, with `ε`
in degree `1`), with its degrees reversed.

## Main definitions

* `TauCeti.dualNumberNegGrading`: the grading of `R[ε]` with `ε` in degree `-1`.

## Main results

* `TauCeti.isDGAlgebra_dualNumber`: with this grading and zero differential, `R[ε]` is a
  differential graded algebra.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.2.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open DualNumber

namespace TauCeti

variable (R : Type*) [CommRing R]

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
theorem eps_mem_dualNumberNegGrading : (ε : R[ε]) ∈ dualNumberNegGrading R (-1) := by
  simp [mem_dualNumberNegGrading_iff]

variable (R) in
/-- The dual numbers `R[ε]`, with `ε` in degree `-1` and zero differential, are a **differential
graded algebra**. -/
theorem isDGAlgebra_dualNumber :
    IsDGAlgebra (dualNumberNegGrading R) (0 : R[ε] →ₗ[R] R[ε]) :=
  isDGAlgebra_zero _

end TauCeti
