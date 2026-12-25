/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Laurent.Regular
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Functions regular at zero and at infinity: checks

Let `K` be a field and `v` the variable of `K(v)`. These are checks for the ring `A₀` of functions
regular at `v = 0` (`TauCeti.RationalSpecialization.regularSubring 0`), the ring `A_∞` of functions
regular at `v = ∞` (the valuation ring of `TauCeti.Place.infty K`), and the substitution
`v ↦ v⁻¹`.

* `(1 − v²)/(1 − v⁴)` lies in `A₀` and has value `1` at `0`.
* `v⁻¹` does not lie in `A₀`.
* The quantum integer `[2] = v + v⁻¹` lies in the image `A` of `ℤ[v, v⁻¹]` in `K(v)`, is fixed by
  `v ↦ v⁻¹`, and lies neither in `A₀` nor in `A_∞`.
* Its inverse `[2]⁻¹ = v/(1 + v²)` lies in `v A₀ ∩ v⁻¹ A_∞`, which is stated as
  `v⁻¹ [2]⁻¹ ∈ A₀` and `v [2]⁻¹ ∈ A_∞`.

The formula for `[2]⁻¹` and the membership of `[2]` in `A` hold over every integral domain `K`.
-/

public section

open Equiv Polynomial TauCeti.RationalSpecialization
open scoped LaurentPolynomial

namespace TauCeti.LaurentRegularChecks

section Domain

variable (K : Type*) [CommRing K] [IsDomain K]

/-- `[2] = v + v⁻¹` lies in the image of `ℤ[v, v⁻¹]` in `K(v)`. -/
theorem X_add_inv_X_mem_range : (RatFunc.X + RatFunc.X⁻¹ : RatFunc K) ∈
    ((laurentToRatFunc K).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))).range :=
  ⟨LaurentPolynomial.T 1 + LaurentPolynomial.T (-1), by simp⟩

/-- `[2]⁻¹ = v/(1 + v²)`. -/
theorem inv_X_add_inv_X :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc K)⁻¹ = RatFunc.X / (1 + RatFunc.X ^ 2) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (K := K) X_ne_zero
  have h : (RatFunc.X + RatFunc.X⁻¹ : RatFunc K) = (1 + RatFunc.X ^ 2) / RatFunc.X := by
    field_simp
    ring
  rw [h, inv_div]

end Domain

variable (K : Type*) [Field K]

private theorem eval_zero_one_sub_X_sq_div_one_sub_X_pow_four :
    RatFunc.eval (RingHom.id K) 0 ((1 - RatFunc.X ^ 2) / (1 - RatFunc.X ^ 4)) = 1 := by
  have h := RingHom.eval_algebraMap_div_algebraMap (RingHom.id K) (a := 0)
    (p := 1 - X ^ 2) (q := 1 - X ^ 4) (by simp)
  simp only [map_sub, map_one, map_pow, RatFunc.algebraMap_X, eval₂_id] at h
  simp [h]

private theorem inv_one_add_X_sq_mem_regularSubring_zero :
    (1 + RatFunc.X ^ 2 : RatFunc K)⁻¹ ∈ regularSubring 0 := by
  have h : (1 + X ^ 2 : K[X]) ≠ 0 := by
    simpa [add_comm] using X_pow_add_C_ne_zero two_pos (1 : K)
  simpa using (inv_algebraMap_mem_regularSubring_iff (t := (0 : K)) h).2 (by simp)

/-- `(1 − v²)/(1 − v⁴)` is regular at `0`. -/
theorem one_sub_X_sq_div_one_sub_X_pow_four_mem_regularSubring_zero :
    ((1 - RatFunc.X ^ 2) / (1 - RatFunc.X ^ 4) : RatFunc K) ∈ regularSubring 0 := by
  have h := RatFunc.eval₂_denom_ne_zero
    ((eval_zero_one_sub_X_sq_div_one_sub_X_pow_four K).trans_ne one_ne_zero)
  rwa [eval₂_id, ← mem_regularSubring_iff] at h

/-- `(1 − v²)/(1 − v⁴)` has value `1` at `0`. -/
theorem regularEval_zero_one_sub_X_sq_div_one_sub_X_pow_four :
    regularEval 0 ⟨_, one_sub_X_sq_div_one_sub_X_pow_four_mem_regularSubring_zero K⟩ = 1 := by
  rw [regularEval_apply, eval_zero_one_sub_X_sq_div_one_sub_X_pow_four]

/-- `v⁻¹` is not regular at `0`. -/
theorem inv_X_notMem_regularSubring_zero : (RatFunc.X : RatFunc K)⁻¹ ∉ regularSubring 0 := by
  have h := inv_algebraMap_mem_regularSubring_iff (t := (0 : K)) X_ne_zero
  rw [RatFunc.algebraMap_X] at h
  simp [h]

/-- `[2] = v + v⁻¹` is fixed by `v ↦ v⁻¹`. -/
theorem branchPointAut_swap_zero_two_X_add_inv_X :
    RatFunc.branchPointAut K (swap 0 2) (RatFunc.X + RatFunc.X⁻¹) = RatFunc.X + RatFunc.X⁻¹ := by
  simp [add_comm]

/-- `[2] = v + v⁻¹` is not regular at `0`. -/
theorem X_add_inv_X_notMem_regularSubring_zero :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc K) ∉ regularSubring 0 := fun h ↦ by
  have hX : (RatFunc.X : RatFunc K) ∈ regularSubring 0 := by
    simp
  exact inv_X_notMem_regularSubring_zero K (by simpa using sub_mem h hX)

/-- `[2] = v + v⁻¹` is not regular at `∞`. -/
theorem X_add_inv_X_notMem_integers_infty :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc K) ∉ (Place.infty K).integers := by
  rw [← RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff,
    branchPointAut_swap_zero_two_X_add_inv_X]
  exact X_add_inv_X_notMem_regularSubring_zero K

/-- `[2]⁻¹` lies in `v A₀`. -/
theorem inv_X_mul_inv_X_add_inv_X_mem_regularSubring_zero :
    (RatFunc.X⁻¹ * (RatFunc.X + RatFunc.X⁻¹)⁻¹ : RatFunc K) ∈ regularSubring 0 := by
  rw [inv_X_add_inv_X, ← mul_div_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero, one_div]
  exact inv_one_add_X_sq_mem_regularSubring_zero K

/-- `[2]⁻¹` lies in `v⁻¹ A_∞`. -/
theorem X_mul_inv_X_add_inv_X_mem_integers_infty :
    (RatFunc.X * (RatFunc.X + RatFunc.X⁻¹)⁻¹ : RatFunc K) ∈ (Place.infty K).integers := by
  rw [← RatFunc.branchPointAut_swap_zero_two_mem_regularSubring_zero_iff, map_mul, map_inv₀,
    branchPointAut_swap_zero_two_X_add_inv_X, RatFunc.branchPointAut_swap_zero_two_X]
  exact inv_X_mul_inv_X_add_inv_X_mem_regularSubring_zero K

end TauCeti.LaurentRegularChecks
