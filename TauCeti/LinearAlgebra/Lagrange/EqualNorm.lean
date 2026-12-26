/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Lagrange

/-!
# Lagrange basis polynomials at nodes of equal norm

Let `K` be a field with an involution `star`, such as `ℂ` with complex conjugation, and let the
nodes `v k`, `k ∈ s`, all have the norm `v k * star (v k)` of the node `v i`; over `ℂ` these are
nodes on a circle centred at `0`. Then the Lagrange basis polynomial `L_i` of the node `v i`,
rescaled by `v i`, is its constant term times a product of factors `1 - t λ`, where `λ` runs over
the quotients `star (v k) / star (v i)`.

## Main results

* `Lagrange.eval_basis_mul_of_mul_star_eq`:
  `L_i (v i * t) = L_i (0) * ∏ k ∈ s.erase i, (1 - t * (star (v i))⁻¹ * star (v k))`.

## References

* The identity for all the roots of a polynomial over `ℂ` is a step of
  `New.Variety.eval_localTerm_eq_mul_det` in `src/Lib/Shimura/Uniformisation/BallModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open Finset Polynomial

namespace Lagrange

variable {ι K : Type*} [Field K] [StarRing K] [DecidableEq ι] {s : Finset ι} {v : ι → K} {i : ι}

/-- **Lagrange basis polynomials at nodes of equal norm.** If the nodes `v k`, `k ∈ s`, all have
the norm `v k * star (v k) = v i * star (v i)` of the node `v i`, the Lagrange basis polynomial
`L_i` satisfies `L_i (v i * t) = L_i (0) * ∏ k ∈ s.erase i, (1 - t (star (v i))⁻¹ star (v k))`. -/
theorem eval_basis_mul_of_mul_star_eq (h : ∀ k ∈ s, v k * star (v k) = v i * star (v i)) (t : K) :
    (Lagrange.basis s v i).eval (v i * t) =
      (Lagrange.basis s v i).eval 0 *
        ∏ k ∈ s.erase i, (1 - t * (star (v i))⁻¹ * star (v k)) := by
  simp only [eval_basis, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk := h k (mem_of_mem_erase hk)
  rcases eq_or_ne (v i) 0 with hi | hi
  · -- all the nodes are `0`
    have : v k = 0 := by simpa [hi] using hk
    simp [hi, this]
  · have hi' : star (v i) ≠ 0 := star_ne_zero.2 hi
    have hv : (star (v i))⁻¹ * star (v k) * v k = v i := by
      field_simp
      linear_combination hk
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (-t) * hv

end Lagrange
