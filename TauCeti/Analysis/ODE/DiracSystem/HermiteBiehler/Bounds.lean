/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Bound
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Relative bounds for finite Dirac Hermite–Biehler functions

The two finite Dirac Hermite–Biehler functions, divided by the free
exponential, have modulus between the exponentials of minus and plus the
integrated norm of the potential throughout the closed upper half-plane.
These estimates give the denominator comparison with the free Dirac
de Branges space, and bound the quotients `E~ / E` and `E / E~` by
`exp (2 ∫₀ᵗ |q|)` there. On the closed upper half-plane, `|E(t, z)|` and
`|E~(t, z)|` are also at most `2 e^{t Im z} |a(t, z)|`, with `a` the scattering function.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

private theorem norm_diracScatteringA_add_signedB_bounds
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im)
    (B : ℂ) (hB : ‖B‖ = ‖diracScatteringB q t z‖) :
    Real.exp (-(∫ s in (0 : ℝ)..t, ‖q s‖)) ≤ ‖diracScatteringA q t z + B‖ ∧
      ‖diracScatteringA q t z + B‖ ≤ Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖) := by
  let m := ∫ s in (0 : ℝ)..t, ‖q s‖
  let A := diracScatteringA q t z
  have hsum : ‖A‖ + ‖B‖ ≤ Real.exp m := calc
    _ ≤ Real.cosh m + Real.sinh m := add_le_add (norm_diracScatteringA_le hq ht hz)
      (hB.le.trans (norm_diracScatteringB_le hq ht hz))
    _ = Real.exp m := Real.cosh_add_sinh m
  have henergy : 1 ≤ ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
    rw [hB]
    exact one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hq ht hz
  have hsub : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le A (-B)
  have hm : 0 < Real.exp m := Real.exp_pos m
  refine ⟨?_, (norm_add_le A B).trans hsum⟩
  rw [Real.exp_neg, ← one_div, div_le_iff₀ hm]
  calc
    1 ≤ (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by
      linarith only [henergy, sq_sub_sq ‖A‖ ‖B‖]
    _ ≤ ‖A + B‖ * (‖A‖ + ‖B‖) := by gcongr
    _ ≤ ‖A + B‖ * Real.exp m := by gcongr

/-- The modulus of the Neumann Dirac Hermite–Biehler function relative to the free
exponential lies between `exp (-∫₀ᵗ |q|)` and `exp (∫₀ᵗ |q|)` on the closed upper half-plane. -/
theorem norm_diracHermiteBiehler_div_exp_bounds
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    Real.exp (-(∫ s in (0 : ℝ)..t, ‖q s‖)) ≤
      ‖diracHermiteBiehler q t z / exp (-I * (t * z))‖ ∧
    ‖diracHermiteBiehler q t z / exp (-I * (t * z))‖ ≤
      Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [diracHermiteBiehler_eq_exp_mul_diracScatteringA_add (uIcc_of_le ht ▸ hq),
    mul_comm, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  exact norm_diracScatteringA_add_signedB_bounds hq ht hz _ rfl

/-- The Dirichlet Dirac Hermite–Biehler function satisfies the same two-sided relative
modulus estimate as the Neumann function on the closed upper half-plane. -/
theorem norm_diracHermiteBiehlerDirichlet_div_exp_bounds
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    Real.exp (-(∫ s in (0 : ℝ)..t, ‖q s‖)) ≤
      ‖diracHermiteBiehlerDirichlet q t z / exp (-I * (t * z))‖ ∧
    ‖diracHermiteBiehlerDirichlet q t z / exp (-I * (t * z))‖ ≤
      Real.exp (∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [diracHermiteBiehlerDirichlet_eq_neg_I_mul_exp_mul_diracScatteringA_sub
    (uIcc_of_le ht ▸ hq), mul_right_comm, mul_div_cancel_right₀ _ (exp_ne_zero _),
    norm_mul, norm_neg, norm_I, one_mul, sub_eq_add_neg]
  exact norm_diracScatteringA_add_signedB_bounds hq ht hz _ (norm_neg _)

/-- On the closed upper half-plane, `‖E~(t, z) / E(t, z)‖ ≤ exp (2 ∫₀ᵗ |q|)`. -/
theorem norm_diracHermiteBiehlerDirichlet_div_diracHermiteBiehler_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z‖ ≤
      Real.exp (2 * ∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [← div_div_div_cancel_right₀ (exp_ne_zero (-I * (t * z))), norm_div, two_mul,
    ← sub_neg_eq_add, Real.exp_sub]
  exact div_le_div₀ (Real.exp_nonneg _)
    (norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz).2 (Real.exp_pos _)
    (norm_diracHermiteBiehler_div_exp_bounds hq ht hz).1

/-- On the closed upper half-plane, `‖E(t, z) / E~(t, z)‖ ≤ exp (2 ∫₀ᵗ |q|)`. -/
theorem norm_diracHermiteBiehler_div_diracHermiteBiehlerDirichlet_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z‖ ≤
      Real.exp (2 * ∫ s in (0 : ℝ)..t, ‖q s‖) := by
  rw [← div_div_div_cancel_right₀ (exp_ne_zero (-I * (t * z))), norm_div, two_mul,
    ← sub_neg_eq_add, Real.exp_sub]
  exact div_le_div₀ (Real.exp_nonneg _) (norm_diracHermiteBiehler_div_exp_bounds hq ht hz).2
    (Real.exp_pos _) (norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz).1

/-- On the closed upper half-plane `|b(t, z)| ≤ |a(t, z)|`, so a sum `a + B` with `|B| = |b|` has
modulus at most `2 |a|`. -/
private theorem norm_diracScatteringA_add_signedB_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im)
    (B : ℂ) (hB : ‖B‖ = ‖diracScatteringB q t z‖) :
    ‖diracScatteringA q t z + B‖ ≤ 2 * ‖diracScatteringA q t z‖ := by
  have h := (norm_diracScatteringB_lt_norm_diracScatteringA hq ht hz).le
  rw [← hB] at h
  exact (norm_add_le _ _).trans (by linarith)

/-- For `q` integrable on `[0, t]`, `|E(t, z)| ≤ 2 e^{t Im z} |a(t, z)|` on the closed upper
half-plane. -/
theorem norm_diracHermiteBiehler_le_two_mul
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracHermiteBiehler q t z‖ ≤ 2 * Real.exp (t * z.im) * ‖diracScatteringA q t z‖ := by
  have he : ‖exp (-I * (t * z))‖ = Real.exp (t * z.im) := by
    rw [← mul_assoc, norm_cexp_neg_I_mul]
  calc ‖diracHermiteBiehler q t z‖
      = Real.exp (t * z.im) * ‖diracScatteringA q t z + diracScatteringB q t z‖ := by
        rw [diracHermiteBiehler_eq_exp_mul_diracScatteringA_add (uIcc_of_le ht ▸ hq), norm_mul, he]
    _ ≤ Real.exp (t * z.im) * (2 * ‖diracScatteringA q t z‖) := by
        gcongr
        exact norm_diracScatteringA_add_signedB_le hq ht hz _ rfl
    _ = 2 * Real.exp (t * z.im) * ‖diracScatteringA q t z‖ := by ring

/-- For `q` integrable on `[0, t]`, `|E~(t, z)| ≤ 2 e^{t Im z} |a(t, z)|` on the closed upper
half-plane. -/
theorem norm_diracHermiteBiehlerDirichlet_le_two_mul
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖diracHermiteBiehlerDirichlet q t z‖ ≤
      2 * Real.exp (t * z.im) * ‖diracScatteringA q t z‖ := by
  have he : ‖-I * exp (-I * (t * z))‖ = Real.exp (t * z.im) := by
    rw [norm_mul, norm_neg, norm_I, one_mul, ← mul_assoc, norm_cexp_neg_I_mul]
  calc ‖diracHermiteBiehlerDirichlet q t z‖
      = Real.exp (t * z.im) * ‖diracScatteringA q t z + -diracScatteringB q t z‖ := by
        rw [diracHermiteBiehlerDirichlet_eq_neg_I_mul_exp_mul_diracScatteringA_sub
          (uIcc_of_le ht ▸ hq), norm_mul, he, sub_eq_add_neg]
    _ ≤ Real.exp (t * z.im) * (2 * ‖diracScatteringA q t z‖) := by
        gcongr
        exact norm_diracScatteringA_add_signedB_le hq ht hz _ (norm_neg _)
    _ = 2 * Real.exp (t * z.im) * ‖diracScatteringA q t z‖ := by ring

end TauCeti
