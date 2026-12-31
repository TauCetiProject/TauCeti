/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The joint density of a Gaussian variable and Gamma variables

The joint density of a centred Gaussian variable `x` of variance `1 / r` and independent Gamma
variables `cᵢ` of shapes `aᵢ` and rate `r` is, for `cᵢ ≥ 0`, a constant times
`exp (-(r / 2) x²) ∏ᵢ cᵢ ^ (aᵢ - 1) exp (-r cᵢ)`; it is zero if some `cᵢ` is negative. This is the
joint density of the corner entry and the squares of the border entries of a bordered random matrix
whose corner entry has the law `N(0, 1/r)` and is independent of the border entries, which are
themselves independent with squares of Gamma laws of shapes `aᵢ` and rate `r`.

## Main results

* `TauCeti.Probability.gaussianPDF_mul_prod_gammaPDF`: this product formula, with the constant.
* `TauCeti.Probability.lintegral_finCons_gaussianReal_pi_gammaMeasure`: integrals against the joint
  law of a Gaussian variable and independent Gamma variables, listed in one vector.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The product of the density of `N(0, 1/r)` at `x` and the densities of Gamma laws of rate `r` and
shapes `aᵢ` at `cᵢ ≥ 0`, with the constants collected in front. For `r ≤ 0` both sides are zero. -/
theorem gaussianPDF_mul_prod_gammaPDF {ι : Type*} [Fintype ι] (r : ℝ) (a : ι → ℝ) (x : ℝ)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    gaussianPDF 0 r⁻¹.toNNReal x * ∏ i, gammaPDF (a i) r (c i) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * √r) *
          (∏ i, ENNReal.ofReal (r ^ a i / Real.Gamma (a i))) *
        ENNReal.ofReal (Real.exp (-(r / 2) * x ^ 2) *
          ∏ i, (c i ^ (a i - 1) * Real.exp (-(r * c i)))) := by
  have hnonneg (i : ι) : 0 ≤ c i ^ (a i - 1) * Real.exp (-(r * c i)) :=
    mul_nonneg (Real.rpow_nonneg (hc i) _) (Real.exp_nonneg _)
  have hgauss : gaussianPDF 0 r⁻¹.toNNReal x = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * √r) *
      ENNReal.ofReal (Real.exp (-(r / 2) * x ^ 2)) := by
    rw [gaussianPDF, gaussianPDFReal_toNNReal_inv, ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hgamma (i : ι) : gammaPDF (a i) r (c i) = ENNReal.ofReal (r ^ a i / Real.Gamma (a i)) *
      ENNReal.ofReal (c i ^ (a i - 1) * Real.exp (-(r * c i))) := by
    rw [gammaPDF_of_nonneg (hc i), mul_assoc, ENNReal.ofReal_mul' (hnonneg i)]
  rw [hgauss, Finset.prod_congr rfl fun i _ ↦ hgamma i, Finset.prod_mul_distrib,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnonneg i]
  ring

/-- Integrals against the joint law of a Gaussian variable and independent Gamma variables, as
Lebesgue integrals over the vectors `z` with the Gaussian variable `z 0` and the Gamma variables
`z i.succ`. -/
theorem lintegral_finCons_gaussianReal_pi_gammaMeasure {n : ℕ} (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a r : Fin n → ℝ) {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ c, g (Fin.cons x c) ∂Measure.pi (fun i ↦ gammaMeasure (a i) (r i)) ∂gaussianReal m v =
      ∫⁻ z, (gaussianPDF m v (z 0) * ∏ i : Fin n, gammaPDF (a i) (r i) (z i.succ)) * g z := by
  have hpdf : Measurable fun c : Fin n → ℝ ↦ ∏ i, gammaPDF (a i) (r i) (c i) :=
    Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_gammaPDF _ _).comp (measurable_pi_apply i)
  have hdens : Measurable fun z : ℝ × (Fin n → ℝ) ↦
      gaussianPDF m v z.1 * ∏ i, gammaPDF (a i) (r i) (z.2 i) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul (hpdf.comp measurable_snd)
  have hgc : Measurable fun z : ℝ × (Fin n → ℝ) ↦ g (Fin.cons z.1 z.2) := hg.comp_finCons
  calc _ = ∫⁻ z, g (Fin.cons z.1 z.2) ∂(volume : Measure (ℝ × (Fin n → ℝ))).withDensity
        fun z ↦ gaussianPDF m v z.1 * ∏ i, gammaPDF (a i) (r i) (z.2 i) := by
        rw [gaussianReal_of_var_ne_zero _ hv, pi_gammaMeasure_eq_withDensity,
          Measure.volume_eq_prod, ← prod_withDensity (measurable_gaussianPDF _ _) hpdf,
          lintegral_prod _ hgc.aemeasurable]
    _ = ∫⁻ z : ℝ × (Fin n → ℝ), (gaussianPDF m v z.1 * ∏ i, gammaPDF (a i) (r i) (z.2 i)) *
        g (Fin.cons z.1 z.2) := lintegral_withDensity_eq_lintegral_mul _ hdens hgc
    _ = _ := by
        rw [← (volume_preserving_finCons ℝ n).lintegral_comp_emb
          (MeasureTheory.measurableEmbedding_finCons (α := fun _ ↦ ℝ))]
        simp only [Fin.cons_zero, Fin.cons_succ]

end TauCeti.Probability
