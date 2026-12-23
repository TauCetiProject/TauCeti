/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse.Involution

/-!
# Monic reciprocals

For a polynomial with nonzero constant term, normalize its reversal to leading
coefficient one. This is the change of polynomial parameter under inversion
of the operator in a band representation.
-/

public section

namespace Polynomial

/-- Having unit constant coefficient is preserved by powers. -/
theorem isUnit_coeff_zero_pow {R : Type*} [Semiring R] {p : R[X]}
    (h : IsUnit (p.coeff 0)) (r : ℕ) : IsUnit ((p ^ r).coeff 0) := by
  change IsUnit (constantCoeff (p ^ r))
  rw [map_pow]
  exact h.pow r

variable {K : Type*} [Field K] {f : K[X]}

/-- The reciprocal normalized by the constant coefficient. This gives zero when
the constant coefficient vanishes. -/
noncomputable def monicReciprocal (f : K[X]) : K[X] :=
  C (f.coeff 0)⁻¹ * f.reverse

/-- Coefficient normalization in terms of ordinary polynomial reversal. -/
theorem monicReciprocal_eq (f : K[X]) :
    f.monicReciprocal = C (f.coeff 0)⁻¹ * f.reverse := by rfl

/-- The constant coefficient of the normalized reversal. -/
theorem coeff_zero_monicReciprocal (f : K[X]) :
    f.monicReciprocal.coeff 0 = (f.coeff 0)⁻¹ * f.leadingCoeff := by
  rw [monicReciprocal, coeff_C_mul, coeff_zero_reverse]

/-- A nonzero constant coefficient stays nonzero under normalized reversal. -/
theorem coeff_zero_monicReciprocal_ne_zero (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.coeff 0 ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  rw [coeff_zero_monicReciprocal]
  exact mul_ne_zero (inv_ne_zero h) (leadingCoeff_ne_zero.mpr hf)

/-- Normalized reversal preserves degree when the constant coefficient is nonzero. -/
theorem natDegree_monicReciprocal (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.natDegree = f.natDegree := by
  rw [monicReciprocal, natDegree_C_mul (inv_ne_zero h), reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero]

/-- Normalized reversal is monic even if the input is not. -/
theorem monic_monicReciprocal (h : f.coeff 0 ≠ 0) : f.monicReciprocal.Monic := by
  rw [Monic, monicReciprocal, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero h, inv_mul_cancel₀ h]

/-- Reversing the normalized reciprocal yields a divisor of the original polynomial. -/
theorem reverse_monicReciprocal_dvd (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.reverse ∣ f := by
  refine ⟨C (f.coeff 0), ?_⟩
  rw [monicReciprocal, reverse_mul_of_domain, reverse_C, reverse_reverse_of_coeff_zero_ne_zero h,
    mul_comm _ (C _), ← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul]

/-- Normalized reversal is involutive on monic polynomials with nonzero constant term. -/
@[simp] theorem Monic.monicReciprocal_monicReciprocal (hf : f.Monic) (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.monicReciprocal = f := by
  rw [monicReciprocal, coeff_zero_monicReciprocal, hf.leadingCoeff, mul_one, inv_inv,
    monicReciprocal, reverse_mul_of_domain, reverse_C, reverse_reverse_of_coeff_zero_ne_zero h,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul]

end Polynomial
