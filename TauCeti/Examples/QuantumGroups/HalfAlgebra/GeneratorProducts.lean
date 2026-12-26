/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import Mathlib.Tactic.LinearCombination

/-!
# A rational vector with norm `1 + (24/25) χ i j` in the half quantum algebra

For `i ≠ j` the products `θᵢ θⱼ` and `θⱼ θᵢ` of the half algebra have norm `1` and inner product
`χ i j`, so `α θᵢ θⱼ + β θⱼ θᵢ` has norm `α² + β² + 2 α β χ i j`
(`TauCeti.halfPairing_smul_add_smul_self`). Over a field in which `2`, `3` and `5` are not zero, the
vector with `α = 3/5` and `β = 4/5` has norm `1 + (24/25) χ i j`, and it is none of `± θᵢ θⱼ`,
`± θⱼ θᵢ`.

The motivation is Lusztig's characterization of the canonical basis up to sign by almost unit norms.
In type `A₂`, where `χ i j = v⁻¹`, these two products are its elements in degree `αᵢ + αⱼ`. The
vector above suggests that the characterization fails for rational coefficients; that conclusion is
not stated here.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2 and §14.2.
-/

public section

namespace TauCeti.Examples

variable {I K : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

local notation "θ" => halfGenerator χ hχ

/-- **A rational vector with norm `1 + (24/25) χ i j`.** Over a field in which `30 ≠ 0`, for
`i ≠ j`, the vector `x = (3 θᵢ θⱼ + 4 θⱼ θᵢ) / 5` has this norm, and is none of `± θᵢ θⱼ`,
`± θⱼ θᵢ`. -/
theorem halfPairing_three_fifths_four_fifths (h30 : (30 : K) ≠ 0) {i j : I} (h : i ≠ j) :
    let x := (3 / 5 : K) • (θ i * θ j) + (4 / 5 : K) • (θ j * θ i)
    halfPairing χ hχ x x = 1 + 24 / 25 * χ i j ∧ x ≠ θ i * θ j ∧ x ≠ -(θ i * θ j) ∧
      x ≠ θ j * θ i ∧ x ≠ -(θ j * θ i) := by
  intro x
  have h2 : (2 : K) ≠ 0 := fun e => h30 (by linear_combination 15 * e)
  have h3 : (3 : K) ≠ 0 := fun e => h30 (by linear_combination 10 * e)
  have h5 : (5 : K) ≠ 0 := fun e => h30 (by linear_combination 6 * e)
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have hij (c : K) (hc : c ^ 2 = 1) : x ≠ c • (θ i * θ j) :=
    smul_halfGenerator_mul_add_smul_ne_smul χ hχ h (by rw [hc]; field_simp; norm_num)
      (by simp [h2, h3, h4, h5])
  have hji (c : K) (hc : c ^ 2 = 1) : x ≠ c • (θ j * θ i) := by
    rw [show x = (4 / 5 : K) • (θ j * θ i) + (3 / 5 : K) • (θ i * θ j) from add_comm _ _]
    exact smul_halfGenerator_mul_add_smul_ne_smul χ hχ h.symm (by rw [hc]; field_simp; norm_num)
      (by simp [h2, h3, h4, h5])
  refine ⟨?_, by simpa only [one_smul] using hij 1 (one_pow 2),
    by simpa only [neg_one_smul] using hij (-1) neg_one_sq,
    by simpa only [one_smul] using hji 1 (one_pow 2),
    by simpa only [neg_one_smul] using hji (-1) neg_one_sq⟩
  rw [halfPairing_smul_add_smul_self χ hχ h, show (25 : K) = 5 ^ 2 by norm_num]
  field_simp
  ring

end TauCeti.Examples
