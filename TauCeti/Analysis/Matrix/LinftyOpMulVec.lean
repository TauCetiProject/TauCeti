/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Polynomial weights under matrix-vector products

For the sup norm on vectors and the induced `L∞` operator norm on matrices, the weight
`1 + ‖A v‖` is at most `(1 + ‖A‖) (1 + ‖v‖)`. Weights of this form measure polynomial growth, as in
the moments of Fock vectors (`TauCeti.Fock.moment`).

## Main results

* `Matrix.linfty_op_one_add_enorm_mulVec_le`: `1 + ‖A v‖ₑ ≤ (1 + ‖A‖ₑ) (1 + ‖v‖ₑ)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), at commit `bc0e48a9c6`, file
`src/Lib/Weil/Fock/WeightedNorms.lean` (`New.Fock.one_add_enorm_mulVec_le`).
-/

public section

namespace Matrix

open scoped Matrix.Norms.Operator

/-- For the sup norms on vectors and the induced `L∞` operator norm on matrices,
`1 + ‖A v‖ ≤ (1 + ‖A‖) (1 + ‖v‖)`. -/
theorem linfty_op_one_add_enorm_mulVec_le {α l m : Type*} [Fintype l] [Fintype m]
    [NonUnitalSeminormedRing α] (A : Matrix l m α) (v : m → α) :
    1 + ‖A *ᵥ v‖ₑ ≤ (1 + ‖A‖ₑ) * (1 + ‖v‖ₑ) := by
  have h_mulVec : ‖A *ᵥ v‖ₑ ≤ ‖A‖ₑ * ‖v‖ₑ := by
    simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
      linfty_opNNNorm_mulVec A v
  calc 1 + ‖A *ᵥ v‖ₑ ≤ 1 + ‖A‖ₑ * ‖v‖ₑ := by gcongr
    _ ≤ (1 + ‖A‖ₑ) * (1 + ‖v‖ₑ) := by
        rw [add_mul, one_mul, mul_add, mul_one, add_assoc]
        gcongr
        exact le_add_self.trans le_add_self

end Matrix
