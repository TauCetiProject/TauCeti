/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Coefficient Frobenius on finite cutoffs

Substitution of `u ^ p` for `u` acts linearly on coefficient vectors. For lattice stability
tests the target must accommodate the new exponents, while the coefficients themselves stay
fixed. We use `LinearMap.lsum` to place each source coordinate in the target and compare the
result with `Polynomial.expand` on polynomial representatives.
-/

public section

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The target exponent of a source monomial under substitution by the `p`th power. -/
def coefficientFrobeniusIndex (p : ℕ) {N : ℕ} (j : Fin N) : Fin (p * N + 1) :=
  ⟨p * j.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left p j.isLt.le)⟩

/-- The target exponent is the source exponent multiplied by `p`. -/
@[simp]
theorem val_coefficientFrobeniusIndex (p : ℕ) {N : ℕ} (j : Fin N) :
    (coefficientFrobeniusIndex p j).val = p * j.val := by
  simp [coefficientFrobeniusIndex]

section Semiring

variable (R : Type*) [Semiring R] (p N : ℕ)

/-- Transport the coefficients of degrees below `N` along `j ↦ p * j`, adding coefficients
whose exponents coincide. The target includes degree `p * N` so it contains degree zero
even when `p = 0`. -/
noncomputable def coefficientFrobeniusCutoff : (Fin N → R) →ₗ[R] Fin (p * N + 1) → R :=
  LinearMap.lsum R (fun _ : Fin N => R) ℕ fun j =>
    LinearMap.single R (fun _ : Fin (p * N + 1) => R)
      (coefficientFrobeniusIndex p j)

variable {R N}

/-- A monomial retains its coefficient at the new exponent, even for `p = 0`. -/
@[simp]
theorem coefficientFrobeniusCutoff_single (j : Fin N) (x : R) :
    coefficientFrobeniusCutoff R p N (Pi.single j x) =
      Pi.single (coefficientFrobeniusIndex p j) x := by
  rw [coefficientFrobeniusCutoff, LinearMap.lsum_piSingle, LinearMap.coe_single]

/-- At each target degree, sum over all source exponents mapping to that degree. -/
theorem coefficientFrobeniusCutoff_apply (v : Fin N → R) (k : Fin (p * N + 1)) :
    coefficientFrobeniusCutoff R p N v k =
      ∑ j : Fin N, if p * j.val = k.val then v j else 0 := by
  simp [coefficientFrobeniusCutoff, LinearMap.sum_apply, Finset.sum_apply,
    Pi.single_apply, Fin.ext_iff, eq_comm]

/-- At `p = 0`, substitution evaluates at one and collects all coefficients in degree zero. -/
@[simp]
theorem coefficientFrobeniusCutoff_zero_apply (v : Fin N → R) (k : Fin (0 * N + 1)) :
    coefficientFrobeniusCutoff R 0 N v k = ∑ j, v j := by
  have hk : k.val = 0 := by simpa using k.isLt
  simp [coefficientFrobeniusCutoff_apply, hk]

variable {p}

/-- Positive dilation allows every source coefficient to be read back at its new degree. -/
@[simp]
theorem coefficientFrobeniusCutoff_apply_coefficientFrobeniusIndex
    (hp : 0 < p) (v : Fin N → R) (j : Fin N) :
    coefficientFrobeniusCutoff R p N v (coefficientFrobeniusIndex p j) = v j := by
  simp [coefficientFrobeniusCutoff_apply, hp.ne', ← Fin.ext_iff]

/-- Increasing the target cutoff to accommodate positive dilation loses no information. -/
theorem coefficientFrobeniusCutoff_injective (hp : 0 < p) :
    Function.Injective (coefficientFrobeniusCutoff R p N) := by
  intro v w h
  funext j
  rw [← coefficientFrobeniusCutoff_apply_coefficientFrobeniusIndex hp v j, h,
    coefficientFrobeniusCutoff_apply_coefficientFrobeniusIndex hp]

end Semiring

open Polynomial

/-- Substitution by `X ^ p` on polynomial representatives realizes the finite transport,
including the case of coincident exponents. -/
theorem expand_sum_monomial_eq_sum_coefficientFrobeniusCutoff
    {R : Type*} [CommSemiring R] (p : ℕ) {N : ℕ} (v : Fin N → R) :
    expand R p (∑ j : Fin N, monomial j.val (v j)) =
      ∑ k : Fin (p * N + 1), monomial k.val (coefficientFrobeniusCutoff R p N v k) := by
  simp only [map_sum, expand_monomial, coefficientFrobeniusCutoff_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (coefficientFrobeniusIndex p j)]
  · simp [mul_comm]
  · intro k _ h
    simp [Fin.ext_iff] at h
    simp [h, eq_comm]
  · simp

end TauCeti.AlgebraicGeometry.ProjectiveBundles
