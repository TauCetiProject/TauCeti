/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Coefficient vectors are separated by linear combinations in a faithful module

Let `M` be a faithful module over a semiring `R`. A finitely supported vector `y : X →₀ R` of
coefficients is determined by the linear combinations `∑ x, y x • g x` of all families
`g : X → M`: the family supported at one index `q` with value `m` gives `y q • m`.

## Main results

* `Finsupp.eq_of_forall_linearCombination_eq`: two coefficient vectors with the same linear
  combinations in a faithful module are equal.
-/

public section

namespace Finsupp

/-- Two finitely supported coefficient vectors over `R` are equal as soon as they give the same
linear combination of every family of elements of a faithful `R`-module. -/
theorem eq_of_forall_linearCombination_eq {R M X : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [FaithfulSMul R M] {y z : X →₀ R}
    (h : ∀ g : X → M, linearCombination R g y = linearCombination R g z) : y = z := by
  classical
  refine ext fun q ↦ FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦ ?_
  simpa only [linearCombination_single_index] using h (Pi.single q m)

end Finsupp
