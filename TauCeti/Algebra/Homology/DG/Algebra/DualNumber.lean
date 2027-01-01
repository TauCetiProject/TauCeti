/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.NegGrading
public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# The dual numbers as a differential graded algebra

Let `R` be a commutative ring. The dual numbers `R[ε] = R[ε]/ε²`, with `ε` in cohomological degree
`-1`, that is in homological degree `1`, and with zero differential, form a differential graded
algebra. It is the exterior algebra on one generator of homological degree `1`, the homology
algebra of the circle, and its differential graded modules are the mixed complexes
(`TauCeti.MixedComplex.dgModuleEquivalence`).

The grading is `TauCeti.dualNumberNegGrading`.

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

/-- The dual numbers `R[ε]`, with `ε` in degree `-1` and zero differential, are a **differential
graded algebra**. -/
theorem isDGAlgebra_dualNumber :
    IsDGAlgebra (dualNumberNegGrading R) (0 : R[ε] →ₗ[R] R[ε]) :=
  isDGAlgebra_zero _

end TauCeti
