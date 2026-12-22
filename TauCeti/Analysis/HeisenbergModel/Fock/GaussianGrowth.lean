/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing

/-!
# Gaussian integrals and bounds for Fock coefficients

A quadratic exponential growth bound below the vacuum decay rate gives an explicit bound
on the norm of the vacuum-weighted integral. When the function is bounded by
powers of squared singular values, the estimate retains the factorial of each row length.
The Gaussian Fourier integral `∫ β₁(y, b) e(b) dμ(b) = 2^|ι| e(y)` is computed from the same
complex Gaussian integral.

## Main results

* `TauCeti.Fock.integral_exp_neg_mul_sum_norm_sq`: the Fock mass of a real Gaussian of rate `b`.
* `TauCeti.Fock.integral_exp_neg_star_dotProduct`: the Gaussian `exp (-|x|²)` has integral one.
* `TauCeti.Fock.norm_integral_gaussian_smul_le_of_growth`: growth at rate `a < 1/2` costs
  `(1/2 - a)⁻¹` per complex coordinate.
* `TauCeti.Fock.norm_integral_gaussian_smul_le_of_row_growth`: the bound for integrands controlled
  by products of powers of squared sizes, retaining the row factorials.
* `TauCeti.Fock.gaussian_mul_gaussian_add_add`: `e(c) e(2x + c) = e(x)² e(x + c)²`.
* `TauCeti.Fock.integral_heisenbergDatum_one_mul_gaussian`: the Gaussian Fourier integral
  `∫ β₁(y, b) e(b) dμ(b) = 2^|ι| e(y)`.

## Provenance

* This is the analytic part of the Gaussian jet estimate in
  [`JetConjugatesAndBounds.lean` of lsernau/grh-lean][short-proof], in particular the estimates
  in `norm_jet_translate_le` and `hasConjugateGrowth_schurCoeffPoly`.
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49967](https://github.com/TauCetiProject/TauCeti/pull/49967).
* `gaussian_mul_gaussian_add_add` and `integral_heisenbergDatum_one_mul_gaussian` are ported from
  `New.Space.Splitting.integral_beta_mul_realVac` in `src/Lib/Weil/MixedModel/RealTheta.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
-/

public section

open MeasureTheory Finset
open scoped ComplexConjugate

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

/-- The Gaussian `exp (-|x|²)` has integral one for the normalised measure `π^{-|ι|} dx`. -/
theorem integral_exp_neg_star_dotProduct :
    ∫ x : ι → ℂ, Complex.exp (-(star x ⬝ᵥ x)) ∂measure ι = 1 := by
  have h := integral_exp_neg_mul_sum_norm_sq (ι := ι) one_pos
  rw [inv_one, one_pow, ← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_one] at h
  rw [← h]
  simp [dotProduct, Complex.conj_mul']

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
    [NormedSpace ℂ V] {s : Finset κ} {n : κ → ℕ} {ρ : (ι → ℂ) → κ → ℝ}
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

/-- The parallelogram law for the Gaussian: `e(c) e(2x + c) = e(x)² e(x + c)²`. -/
theorem gaussian_mul_gaussian_add_add (x c : ι → ℂ) :
    gaussian ι c * gaussian ι (x + (x + c)) = gaussian ι x ^ 2 * gaussian ι (x + c) ^ 2 := by
  simp only [gaussian_apply, ← Complex.exp_add, ← Complex.exp_natCast_mul, Nat.cast_ofNat]
  congr 1
  simp only [Pi.add_apply, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.ofReal_sum]
  have h (i : ι) : Complex.normSq (c i) + Complex.normSq (x i + (x i + c i)) =
      2 * Complex.normSq (x i) + 2 * Complex.normSq (x i + c i) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hs : ∑ i, Complex.normSq (c i) + ∑ i, Complex.normSq (x i + (x i + c i)) =
      2 * ∑ i, Complex.normSq (x i) + 2 * ∑ i, Complex.normSq (x i + c i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h i
  have hs' := congrArg ((↑) : ℝ → ℂ) hs
  push_cast at hs' ⊢
  linear_combination (-1 / 2 : ℂ) * hs'

/-- The **Gaussian Fourier integral**: `∫ β₁(y, b) e(b) dμ(b) = 2^|ι| e(y)` for the bicharacter
`β₁` of the positive signs and the Fock measure `μ`. -/
theorem integral_heisenbergDatum_one_mul_gaussian [DecidableEq ι] (y : ι → ℂ) :
    ∫ b, heisenbergDatum 1 y b * gaussian ι b ∂measure ι = 2 ^ Fintype.card ι * gaussian ι y := by
  have h_eq (b : ι → ℂ) : heisenbergDatum 1 y b * gaussian ι b =
      Complex.exp (-∑ i, (1 / 2 : ℂ) * (‖b i‖ : ℂ) ^ 2 + ∑ i, (-conj (y i) / 2) * b i +
        ∑ i, (y i / 2) * conj (b i)) := by
    simp only [heisenbergDatum_apply, gaussian_apply, signMatrix_one, Matrix.one_mulVec,
      ← Complex.exp_add]
    congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [h_eq]
  rw [measure_def, integral_smul_measure,
    integral_cexp_neg_sum_mul_norm_sq_add (fun _ ↦ by norm_num), gaussian_apply,
    ENNReal.toReal_ofReal (by positivity), Finset.prod_const, Finset.card_univ, Complex.real_smul]
  have h_exp : ∑ i, -conj (y i) / 2 * (y i / 2) / (1 / 2) = (-∑ i, (‖y i‖ : ℂ) ^ 2) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.conj_mul']
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h_exp, ← mul_assoc, Complex.ofReal_pow, ← mul_pow]
  congr 2
  push_cast
  field_simp

end TauCeti.Fock
