/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Group.Irreducible.Lemmas
import TauCeti.Algebra.Polynomial.Reverse.Involution

/-!
# Monic reciprocals

For a polynomial with nonzero constant term, normalize its reversal to leading
coefficient one. This is the change of polynomial parameter under inversion
of the operator in a band representation. Normalized reversal respects products
and powers, even when the constant coefficient vanishes. It preserves irreducibility
when the constant coefficient is nonzero (`Polynomial.irreducible_monicReciprocal_iff`).
-/

public section

namespace Polynomial

variable {K : Type*} [Semifield K] {f : K[X]}

/-- The reciprocal normalized by the constant coefficient. This gives zero when
the constant coefficient vanishes. -/
noncomputable def monicReciprocal (f : K[X]) : K[X] :=
  C (f.coeff 0)⁻¹ * f.reverse

/-- Coefficient normalization in terms of ordinary polynomial reversal. -/
theorem monicReciprocal_def (f : K[X]) :
    f.monicReciprocal = C (f.coeff 0)⁻¹ * f.reverse := by rfl

@[simp]
theorem monicReciprocal_zero : (0 : K[X]).monicReciprocal = 0 := by
  simp [monicReciprocal_def]

@[simp]
theorem monicReciprocal_C {a : K} (ha : a ≠ 0) : (C a).monicReciprocal = 1 := by
  rw [monicReciprocal_def, coeff_C_zero, reverse_C, ← C_mul, inv_mul_cancel₀ ha, C_1]

@[simp]
theorem monicReciprocal_one : (1 : K[X]).monicReciprocal = 1 := by
  simpa only [C_1] using monicReciprocal_C (one_ne_zero : (1 : K) ≠ 0)

/-- The normalized reciprocal reads coefficients in reverse order and scales
them by the inverse constant term. -/
theorem coeff_monicReciprocal (f : K[X]) (n : ℕ) :
    f.monicReciprocal.coeff n = (f.coeff 0)⁻¹ * f.coeff (revAt f.natDegree n) := by
  rw [monicReciprocal_def, coeff_C_mul, coeff_reverse]

/-- A polynomial equals its normalized reciprocal exactly when its reversal
is its constant term times the polynomial. -/
theorem eq_monicReciprocal_iff (f : K[X]) :
    f = f.monicReciprocal ↔ f.reverse = C (f.coeff 0) * f := by
  by_cases h : f.coeff 0 = 0
  · simp [monicReciprocal_def, h]
  rw [monicReciprocal_def]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · conv_rhs => rhs; rw [he]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]
  · rw [he, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul]

/-- Normalized reversal preserves products. -/
@[simp] theorem monicReciprocal_mul (f g : K[X]) :
    (f * g).monicReciprocal = f.monicReciprocal * g.monicReciprocal := by
  simp only [monicReciprocal, mul_coeff_zero, mul_inv, map_mul, reverse_mul_of_domain]
  exact mul_mul_mul_comm _ _ _ _

/-- Normalized reversal preserves powers. -/
@[simp] theorem monicReciprocal_pow (f : K[X]) (r : ℕ) :
    (f ^ r).monicReciprocal = f.monicReciprocal ^ r := by
  simp only [monicReciprocal, ← constantCoeff_apply, map_pow, ← inv_pow, reverse_pow_of_domain,
    mul_pow]

/-- The constant coefficient of the normalized reversal. -/
@[simp] theorem coeff_zero_monicReciprocal (f : K[X]) :
    f.monicReciprocal.coeff 0 = (f.coeff 0)⁻¹ * f.leadingCoeff := by
  rw [monicReciprocal, coeff_C_mul, coeff_zero_reverse]

/-- A nonzero constant coefficient stays nonzero under normalized reversal. -/
theorem coeff_zero_monicReciprocal_ne_zero (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.coeff 0 ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  rw [coeff_zero_monicReciprocal]
  exact mul_ne_zero (inv_ne_zero h) (leadingCoeff_ne_zero.mpr hf)

/-- In a division algebra, the roots of the normalized reciprocal
are exactly the inverses of the roots of the original polynomial. -/
theorem aeval_inv_monicReciprocal_eq_zero_iff {A : Type*} [DivisionSemiring A] [Algebra K A]
    (h : f.coeff 0 ≠ 0) (x : A) :
    aeval x⁻¹ f.monicReciprocal = 0 ↔ aeval x f = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [inv_zero, ← coeff_zero_eq_aeval_zero', _root_.map_eq_zero]
    exact iff_of_false (coeff_zero_monicReciprocal_ne_zero h) h
  rw [monicReciprocal_def, map_mul, aeval_C,
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero h)).map (algebraMap K A)).mul_right_eq_zero,
    aeval_def, aeval_def, eval₂_inv_reverse_eq_zero_iff _ _ hx]

/-- Normalized reversal preserves degree when the constant coefficient is nonzero. -/
@[simp] theorem natDegree_monicReciprocal (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.natDegree = f.natDegree := by
  rw [monicReciprocal, natDegree_C_mul (inv_ne_zero h), reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero]

/-- Normalized reversal is monic even if the input is not. -/
theorem monic_monicReciprocal (h : f.coeff 0 ≠ 0) : f.monicReciprocal.Monic := by
  rw [Monic, monicReciprocal, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero h, inv_mul_cancel₀ h]

/-- Reversing the normalized reciprocal recovers the original polynomial
divided by its constant coefficient. -/
theorem reverse_monicReciprocal (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.reverse = C (f.coeff 0)⁻¹ * f := by
  rw [monicReciprocal, reverse_mul_of_domain, reverse_C, reverse_reverse_of_coeff_zero_ne_zero h]

/-- The reversal of the normalized reciprocal divides the original polynomial. -/
theorem reverse_monicReciprocal_dvd (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.reverse ∣ f := by
  refine ⟨C (f.coeff 0), ?_⟩
  rw [reverse_monicReciprocal h, mul_comm _ (C _), ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ h, map_one, one_mul]

/-- The reversal divides the normalized reciprocal, even for zero constant term. -/
theorem reverse_dvd_monicReciprocal (f : K[X]) : f.reverse ∣ f.monicReciprocal := by
  rw [monicReciprocal_def]
  exact dvd_mul_left _ _

/-- A polynomial with nonzero constant term is irreducible exactly when its
normalized reciprocal is irreducible. -/
theorem irreducible_monicReciprocal_iff (h : f.coeff 0 ≠ 0) :
    Irreducible f.monicReciprocal ↔ Irreducible f := by
  rw [monicReciprocal_def, irreducible_isUnit_mul (isUnit_C.2 (inv_ne_zero h).isUnit),
    irreducible_reverse_iff_of_coeff_zero_ne_zero h]

/-- Normalized reversal is involutive on monic polynomials with nonzero constant term. -/
@[simp] theorem Monic.monicReciprocal_monicReciprocal (hf : f.Monic) (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.monicReciprocal = f := by
  rw [monicReciprocal, coeff_zero_monicReciprocal, hf.leadingCoeff, mul_one, inv_inv,
    reverse_monicReciprocal h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul]

end Polynomial
