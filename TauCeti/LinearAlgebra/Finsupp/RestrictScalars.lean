/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear combinations with coefficients moved along `algebraMap`

Let `A` be an `R`-algebra and `M` an `A`-module on which `R` acts through `A`. A combination
`∑_i θ_i • v_i` with coefficients `θ_i ∈ R` is the combination with the coefficients
`algebraMap R A θ_i` (`Finsupp.linearCombination_mapRange_algebraMap`). This lets a scalar relation
with coefficients in `R` be used where `A`-linear combinations are expected, as for relations in a
group algebra `A = R'[G]` over an `R`-algebra `R'`.

## Main results

* `Finsupp.linearCombination_mapRange_algebraMap`: `∑_i algebraMap R A θ_i • v_i = ∑_i θ_i • v_i`.
-/

public section

namespace Finsupp

variable {α R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M] [Module R M] [IsScalarTower R A M]

/-- A linear combination with coefficients in `R` is the linear combination over an `R`-algebra
`A` with the coefficients moved along `algebraMap R A`. -/
theorem linearCombination_mapRange_algebraMap (v : α → M) (θ : α →₀ R) :
    linearCombination A v (θ.mapRange (algebraMap R A) (map_zero _)) = linearCombination R v θ := by
  simp only [linearCombination_apply, sum_mapRange_index, zero_smul, implies_true, algebraMap_smul]

end Finsupp
