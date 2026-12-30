/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The joint density of a Gaussian variable and Gamma variables

The density of a centred Gaussian variable of variance `1 / r` and independent Gamma variables of
rate `r` is a constant times `exp (-(r / 2) x²) ∏ᵢ cᵢ ^ (aᵢ - 1) exp (-r cᵢ)`. Bordered random
matrices with a Gaussian corner entry have this density in the corner entry and the squares of the
border entries.

## Main results

* `TauCeti.Probability.gaussianPDF_mul_prod_gammaPDF`: this product formula, with the constant.
-/

public section

open ProbabilityTheory

namespace TauCeti.Probability

/-- The product of the density of `N(0, 1/r)` at `x` and the densities of Gamma laws of rate `r` and
shapes `aᵢ` at `cᵢ ≥ 0`, with the constants collected in front. -/
theorem gaussianPDF_mul_prod_gammaPDF {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (a : ι → ℝ)
    (x : ℝ) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    gaussianPDF 0 r⁻¹.toNNReal x * ∏ i, gammaPDF (a i) r (c i) =
      ENNReal.ofReal (√(2 * Real.pi * r⁻¹))⁻¹ *
          (∏ i, ENNReal.ofReal (r ^ a i / Real.Gamma (a i))) *
        ENNReal.ofReal (Real.exp (-(r / 2) * x ^ 2) *
          ∏ i, (c i ^ (a i - 1) * Real.exp (-(r * c i)))) := by
  have hnonneg (i : ι) : 0 ≤ c i ^ (a i - 1) * Real.exp (-(r * c i)) :=
    mul_nonneg (Real.rpow_nonneg (hc i) _) (Real.exp_nonneg _)
  have hgauss : gaussianPDF 0 r⁻¹.toNNReal x =
      ENNReal.ofReal (√(2 * Real.pi * r⁻¹))⁻¹ * ENNReal.ofReal (Real.exp (-(r / 2) * x ^ 2)) := by
    rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (inv_pos.2 hr).le,
      ENNReal.ofReal_mul (by positivity)]
    congr 3
    field_simp
    ring
  have hgamma (i : ι) : gammaPDF (a i) r (c i) = ENNReal.ofReal (r ^ a i / Real.Gamma (a i)) *
      ENNReal.ofReal (c i ^ (a i - 1) * Real.exp (-(r * c i))) := by
    rw [gammaPDF_of_nonneg (hc i), mul_assoc, ENNReal.ofReal_mul' (hnonneg i)]
  rw [hgauss, Finset.prod_congr rfl fun i _ ↦ hgamma i, Finset.prod_mul_distrib,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnonneg i]
  ring

end TauCeti.Probability
