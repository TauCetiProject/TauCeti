/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.Reverse

/-!
# The reversed partition of unity of the Lagrange basis

The Lagrange basis polynomials `w_j ∏ i ∈ s.erase j, (X - v i)` of distinct nodes `v`, with the
weights `w_j = nodalWeight s v j`, sum to one. Reversing the coefficients at degree `#s - 1` gives
`∑ j ∈ s, w_j ∏ i ∈ s.erase j, (1 - v i X) = X ^ (#s - 1)`.

## Main results

* `Lagrange.sum_C_nodalWeight_mul_prod_erase`: the reversed identity.
-/

public section

open Finset Polynomial

namespace Lagrange

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- For distinct nodes `v i` indexed by a nonempty set `s`, the Lagrange weights
`w j = nodalWeight s v j` satisfy `∑ j ∈ s, w j ∏ i ∈ s.erase j, (1 - v i X) = X ^ (#s - 1)`.
This is the reversal of the identity that the Lagrange basis polynomials sum to one. -/
theorem sum_C_nodalWeight_mul_prod_erase (hv : Set.InjOn v s) (hs : s.Nonempty) :
    ∑ j ∈ s, C (nodalWeight s v j) * ∏ i ∈ s.erase j, (1 - C (v i) * X) =
      X ^ (#s - 1) := by
  calc
    _ = ∑ j ∈ s, (Lagrange.basis s v j).reflect (#s - 1) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have h := reflect_prod (s.erase j) (fun i ↦ X - C (v i)) (fun _ ↦ 1)
        fun i _ ↦ natDegree_X_sub_C_le (v i)
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj] at h
      rw [basis_eq_prod_sub_inv_mul_nodal_div hj, ← nodal_erase_eq_nodal_div hj,
        reflect_C_mul, nodal, h]
      simp [reflect_sub]
    _ = _ := by
      rw [← Polynomial.reflect_sum, sum_basis hv hs, reflect_one]

end Lagrange
