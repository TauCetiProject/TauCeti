/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Comp.Rescale
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Vanishing coefficients below a given order

If the first polynomial has no terms of positive order below `j` and
both constant coefficients equal one, multiplication adds the coefficients
of order `j`. The coefficient semiring need not be commutative.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R] {j : ℕ}

/-- All coefficients of positive order less than `j` are zero. -/
def VanishesBelow (j : ℕ) (p : R[X]) : Prop :=
  ∀ i : ℕ, 0 < i → i < j → p.coeff i = 0

theorem vanishesBelow_iff {p : R[X]} :
    VanishesBelow j p ↔ ∀ i : ℕ, 0 < i → i < j → p.coeff i = 0 := Iff.rfl

@[simp] theorem vanishesBelow_one_right : VanishesBelow j (1 : R[X]) := by
  intro i hi _
  simp [coeff_one, hi.ne']

@[simp] theorem vanishesBelow_one_left (p : R[X]) : VanishesBelow 1 p := by
  intro i hi hi'
  omega

theorem VanishesBelow.mono {p : R[X]} (h : VanishesBelow j p) {i : ℕ} (hi : i ≤ j) :
    VanishesBelow i p := fun k hk hki ↦ h k hk (hki.trans_le hi)

theorem VanishesBelow.mul {p q : R[X]} (hp : VanishesBelow j p) (hq : VanishesBelow j q) :
    VanishesBelow j (p * q) := by
  intro i hi hij
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  have he : a + b = i := Finset.mem_antidiagonal.mp hab
  by_cases ha : 0 < a
  · rw [hp a ha (by omega), zero_mul]
  · rw [hq b (by omega) (by omega), mul_zero]

/-- If p vanishes in positive degrees below j and both constant terms equal one,
the degree-j coefficient of the product is the sum of the degree-j coefficients. -/
theorem coeff_mul_of_vanishesBelow {p q : R[X]} (hj : 0 < j)
    (hp₀ : p.coeff 0 = 1) (hq₀ : q.coeff 0 = 1)
    (hp : VanishesBelow j p) :
    (p * q).coeff j = p.coeff j + q.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, hq₀, mul_one, add_comm]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj), Nat.sub_zero, hp₀, one_mul]
  intro i hi hne
  rw [hp i (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hi), zero_mul]

theorem VanishesBelow.rescale {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    {p : R[X]} (hp : VanishesBelow j p) (t : 𝕜) :
    VanishesBelow j (Polynomial.rescale t p) := by
  intro i hi hij
  rw [coeff_rescale, hp i hi hij, smul_zero]

end Polynomial
