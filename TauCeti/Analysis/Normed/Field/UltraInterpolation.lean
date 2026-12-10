/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Integral interpolation over an ultrametric field

Over an ultrametric normed field `K`, let `x₀, x₁, …` be points of norm at most `1` whose pairwise
differences have norm `1`. A polynomial whose values at all `xᵢ` have norm at most `1` then has all
coefficients of norm at most `1`: Lagrange interpolation at `xᵢ`, `i ≤ deg P`, writes `P` with
denominators `xᵢ - xⱼ` of norm `1`.

## Main results

* `Polynomial.norm_coeff_le_one_of_norm_eval_le_one`: the statement above.

## Provenance

Adapted from `New.norm_coeff_le_one_of_norm_eval_le_one` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ_[p]` to any ultrametric normed field.
-/

public section

open scoped Polynomial

namespace Polynomial

/-- **Integral interpolation.** Over an ultrametric normed field, if the points `x i` have norm at
most `1` and pairwise differences of norm `1`, a polynomial whose values at all `x i` have norm at
most `1` has all coefficients of norm at most `1`. -/
theorem norm_coeff_le_one_of_norm_eval_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : ℕ → K} (hx : ∀ i, ‖x i‖ ≤ 1) (h_sub : ∀ i j, i ≠ j → ‖x i - x j‖ = 1) {P : K[X]}
    (hP : ∀ i, ‖P.eval (x i)‖ ≤ 1) (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by
  -- `S` holds the polynomials whose coefficients have norm at most `1`.
  let S : Subring K[X] := liftsRing (Subring.unitClosedBall K).subtype
  have hC {a : K} (ha : ‖a‖ ≤ 1) : C a ∈ S :=
    ⟨C ⟨a, Subring.mem_unitClosedBall.2 ha⟩, map_C _⟩
  have hX : (X : K[X]) ∈ S := ⟨X, map_X _⟩
  have h_inj : Function.Injective x := fun i j h ↦
    by_contra fun hij ↦ by simpa [h] using h_sub i j hij
  -- In the interpolation formula the denominators `x i - x j` have norm `1`.
  have h_mem : P ∈ S := by
    rw [Lagrange.eq_interpolate (s := Finset.range (P.natDegree + 1)) h_inj.injOn
      (P.degree_le_natDegree.trans_lt (mod_cast by simp))]
    simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
    refine sum_mem fun i _ ↦ mul_mem (hC (hP i)) (prod_mem fun j hj ↦ ?_)
    refine mul_mem (hC ?_) (sub_mem hX (hC (hx j)))
    rw [norm_inv, h_sub i j (Finset.ne_of_mem_erase hj).symm, inv_one]
  obtain ⟨Q, rfl⟩ := h_mem
  rw [coe_mapRingHom, coeff_map]
  exact Subring.mem_unitClosedBall.1 (Q.coeff n).property

end Polynomial
