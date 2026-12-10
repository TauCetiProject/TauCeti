/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.Analysis.SpecialFunctions.Exp.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing

/-!
# Gaussian integral bounds for Fock coefficients

A quadratic exponential growth bound below the vacuum decay rate gives an explicit bound
on the norm of the vacuum-weighted integral. When the function is bounded by
powers of squared singular values, the estimate retains the factorial of each row length.

## Main results

* `TauCeti.Fock.integral_exp_neg_mul_sum_norm_sq`: the Fock mass of a real Gaussian of rate `b`.
* `TauCeti.Fock.norm_integral_gaussian_smul_le_of_growth`: growth at rate `a < 1/2` costs
  `(1/2 - a)⁻¹` per complex coordinate.
* `TauCeti.Fock.norm_integral_gaussian_smul_le_of_row_growth`: the bound for integrands controlled
  by products of powers of squared sizes, retaining the row factorials.

## Provenance

* This is the analytic part of the Gaussian jet estimate in
  [`JetConjugatesAndBounds.lean` of lsernau/grh-lean][short-proof], in particular the estimates
  in `norm_jet_translate_le` and `hasConjugateGrowth_schurCoeffPoly`.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49967](https://github.com/TauCetiProject/TauCeti/pull/49967).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
-/

public section

open MeasureTheory Finset

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

/-- A real Gaussian of rate `b` has mass `b⁻¹` per complex coordinate for the
Fock measure, which divides complex Lebesgue measure by `π` in each coordinate. -/
theorem integral_exp_neg_mul_sum_norm_sq {b : ℝ} (hb : 0 < b) :
    ∫ y : ι → ℂ, Real.exp (-b * ∑ i, ‖y i‖ ^ 2) ∂measure ι = b⁻¹ ^ Fintype.card ι := by
  have h := integral_cexp_neg_sum_mul_norm_sq_add (ι := ι) (a := fun _ ↦ (b : ℂ))
    (fun _ ↦ by simpa using hb) 0 0
  have hvol : ∫ y : ι → ℂ, Real.exp (-b * ∑ i, ‖y i‖ ^ 2) =
      (Real.pi / b) ^ Fintype.card ι := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_div, Complex.exp_zero,
      mul_one, Finset.prod_const, Finset.card_univ, ← Finset.mul_sum, ← neg_mul] at h
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    push_cast [Complex.ofReal_exp]
    exact h
  rw [measure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hvol,
    ← mul_pow]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- If the norm of an integrand grows at rate `a < 1/2` in the squared Euclidean norm,
then integrating it against the vacuum costs a factor `(1/2 - a)⁻¹` per complex
coordinate. The bound only needs to hold almost everywhere. -/
theorem norm_integral_gaussian_smul_le_of_growth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : (ι → ℂ) → V} {a C : ℝ} (ha : a < 1 / 2)
    (hf : ∀ᵐ y ∂measure ι, ‖f y‖ ≤ C * Real.exp (a * ∑ i, ‖y i‖ ^ 2)) :
    ‖∫ y, gaussian ι y • f y ∂measure ι‖ ≤ C * (1 / 2 - a)⁻¹ ^ Fintype.card ι := by
  have hb : 0 < 1 / 2 - a := sub_pos.mpr ha
  have hmass := integral_exp_neg_mul_sum_norm_sq (ι := ι) hb
  have hint : Integrable (fun y : ι → ℂ ↦ Real.exp (-(1 / 2 - a) * ∑ i, ‖y i‖ ^ 2))
      (measure ι) := Integrable.of_integral_ne_zero (hmass.trans_ne (by positivity))
  rw [← hmass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hint.const_mul C)
  filter_upwards [hf] with y hy
  rw [norm_smul, norm_gaussian]
  calc
    _ ≤ Real.exp (-(∑ i, ‖y i‖ ^ 2) / 2) * (C * Real.exp (a * ∑ i, ‖y i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- Suppose a Fock integrand is bounded by a product of powers in squared sizes `ρ`,
with total squared size at most `exp u` times the squared Euclidean norm of the argument.
In particular the `ρ` can be squared singular values at the different complex places.
For any growth parameter `L > 0`, the vacuum integral retains the row factorials and has
an additional Gaussian mass factor `(2 * L + 2)` per complex coordinate. -/
theorem norm_integral_gaussian_smul_le_of_row_growth {V κ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (s : Finset κ) (n : κ → ℕ) (ρ : (ι → ℂ) → κ → ℝ)
    {f : (ι → ℂ) → V} {u L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hρ : ∀ᵐ y ∂measure ι,
      (∀ i ∈ s, 0 ≤ ρ y i) ∧ ∑ i ∈ s, ρ y i ≤ Real.exp u * ∑ j, ‖y j‖ ^ 2)
    (hf : ∀ᵐ y ∂measure ι, ‖f y‖ ≤ C * √(∏ i ∈ s, ρ y i ^ n i)) :
    ‖∫ y, gaussian ι y • f y ∂measure ι‖ ≤
      C * Real.exp ((∑ i ∈ s, ((n i : ℝ) / L + Real.log (n i).factorial + n i * u)) / 2) *
        (2 * L + 2) ^ Fintype.card ι := by
  have hden : 0 < 2 * L + 2 := by positivity
  have hgap : 1 / 2 - L / (2 * L + 2) = (2 * L + 2)⁻¹ := by
    field_simp
    ring
  have hrate : L / (2 * L + 2) < 1 / 2 := sub_pos.mp (hgap ▸ inv_pos.mpr hden)
  rw [← inv_inv (2 * L + 2), ← hgap]
  apply norm_integral_gaussian_smul_le_of_growth hrate
  filter_upwards [hρ, hf] with y hy hfy
  have hs : ∑ i ∈ s, ρ y i ≤ Real.exp u * (2 * L + 2) * ((∑ j, ‖y j‖ ^ 2) / (2 * L + 2)) := by
    rw [mul_assoc, mul_div_cancel₀ _ hden.ne']
    exact hy.2
  refine hfy.trans ((mul_le_mul_of_nonneg_left
    (s.sqrt_prod_pow_le_exp_of_sum_le (ρ y) n hL hy.1 hs) hC).trans_eq ?_)
  rw [Real.exp_add, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]

end TauCeti.Fock
