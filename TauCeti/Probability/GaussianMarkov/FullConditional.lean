/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovRandomField.FullConditional
import TauCeti.Analysis.Convex.Integral
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

/-!
# Full conditionals of quadratic exponentials

For a real symmetric matrix `Q` on a finite set of sites `ι`, the unnormalized quadratic
exponential `x ↦ exp (-(x - μ)ᵀ Q (x - μ) / 2)` has Gaussian single-site full conditionals against
Lebesgue measure: at site `i`, completing the square in `x i` yields conditional variance
`(Q i i)⁻¹` and conditional mean `μ i - (Q i i)⁻¹ ∑_{j ≠ i} Q i j (x j - μ j)` whenever
`0 < Q i i`. When `Q i i ≤ 0`, the exponent is convex along the single-site fibre, so the
normalizer diverges by `ConvexOn.lintegral_exp_eq_top` and both `fullConditional` and
`gaussianPDF` vanish by convention.

## Main results

* `TauCeti.fullConditional_exp_neg_dotProduct_mulVec_div_two`: the full conditional at site `i` of
  `x ↦ exp (-(x - μ)ᵀ Q (x - μ) / 2)` for any symmetric matrix `Q`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29, and (3.18), p. 93.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem siteNormalizer_exp_neg_quad_eq_top (μ : ι → ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (i : ι) (x : ι → ℝ) (hle : Q i i ≤ 0) :
    siteNormalizer (E := fun _ ↦ ℝ) (fun _ ↦ volume)
      (fun z ↦ (exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal) i x = ∞ := by
  set s := ∑ j ∈ univ.erase i, Q i j * (x j - μ j)
  set A := Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0
  have hconv : ConvexOn ℝ Set.univ
      fun y ↦ -(A + 2 * (y - μ i) * s + Q i i * (y - μ i) ^ 2) / 2 := by
    have h1 : ConvexOn ℝ Set.univ fun y : ℝ ↦ (-Q i i / 2) * y ^ 2 := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        (even_two.convexOn_pow (𝕜 := ℝ)).smul (by linarith : 0 ≤ -Q i i / 2)
    have h2 : ConvexOn ℝ Set.univ fun y : ℝ ↦ (Q i i * μ i - s) * y :=
      (LinearMap.mulLeft ℝ (Q i i * μ i - s)).convexOn convex_univ
    have h3 : ConvexOn ℝ Set.univ
        fun _ : ℝ ↦ s * μ i - A / 2 - Q i i * μ i ^ 2 / 2 :=
      convexOn_const _ convex_univ
    exact ((h1.add h2).add h3).congr fun y _ ↦ by simp only [Pi.add_apply]; ring
  rw [siteNormalizer_def]
  simp_rw [ENNReal.ofNNReal_toNNReal, hQ.update_sub_dotProduct_mulVec]
  exact hconv.lintegral_exp_eq_top volume

/-- **Full conditional of a quadratic exponential.** For a symmetric matrix `Q`, the full
conditional at site `i` of the unnormalized density `x ↦ exp (-(x - μ)ᵀ Q (x - μ) / 2)` against
Lebesgue measure is
`gaussianPDF (μ i - (Q i i)⁻¹ ∑_{j ≠ i} Q i j (x j - μ j)) (Q i i)⁻¹.toNNReal`.
When `0 < Q i i`, this is the Lebesgue density of the Gaussian conditional; when `Q i i ≤ 0`,
the site normalizer is infinite and both sides vanish. -/
theorem fullConditional_exp_neg_dotProduct_mulVec_div_two (μ : ι → ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (i : ι) (x : ι → ℝ) :
    fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume)
        (fun z ↦ (Real.exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal) i x =
      gaussianPDF (μ i - (Q i i)⁻¹ * ∑ j ∈ univ.erase i, Q i j * (x j - μ j))
        (Q i i)⁻¹.toNNReal := by
  set s := ∑ j ∈ univ.erase i, Q i j * (x j - μ j)
  set A := Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0
  rcases le_or_gt (Q i i) 0 with hle | hi
  · have hZ := siteNormalizer_exp_neg_quad_eq_top μ hQ i x hle
    have hv0 : (Q i i)⁻¹.toNNReal = 0 := Real.toNNReal_of_nonpos (inv_nonpos.2 hle)
    funext y
    rw [fullConditional_def, hZ, ENNReal.div_top, hv0]
    simp [gaussianPDF_def, gaussianPDFReal]
  · set m := μ i - (Q i i)⁻¹ * s
    set v : ℝ≥0 := (Q i i)⁻¹.toNNReal
    have hv : (v : ℝ) = (Q i i)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hi.le)
    have hv0 : v ≠ 0 := by simpa [← NNReal.coe_ne_zero, hv] using (inv_pos.2 hi).ne'
    set K : ℝ := exp (-(A - s ^ 2 / Q i i) / 2) * √(2 * π * v) with hKdef
    have hK : 0 < K := mul_pos (exp_pos _) (Real.sqrt_pos.2 (by rw [hv]; positivity))
    have hfib (y : ℝ) :
        ((exp (-((Function.update x i y - μ) ⬝ᵥ Q *ᵥ (Function.update x i y - μ)) / 2)).toNNReal :
          ℝ≥0∞) = ENNReal.ofReal K * gaussianPDF m v y := by
      rw [gaussianPDF_def, ← ENNReal.ofReal_mul hK.le, ENNReal.ofNNReal_toNNReal,
        hQ.update_sub_dotProduct_mulVec, gaussianPDFReal_def]
      congr 1
      have : √(2 * π * v) ≠ 0 := (Real.sqrt_pos.2 (by rw [hv]; positivity)).ne'
      have hsq : -(A + 2 * (y - μ i) * s + Q i i * (y - μ i) ^ 2) / 2 =
          -(A - s ^ 2 / Q i i) / 2 + -(y - m) ^ 2 / (2 * v) := by
        simp only [hv, m]; field_simp; ring
      rw [hsq, exp_add, hKdef]; field_simp
    funext y
    rw [fullConditional_def, siteNormalizer_def, hfib]
    simp_rw [hfib]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianPDF_eq_one m hv0,
      mul_one, mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hK).ne'
        ENNReal.ofReal_ne_top]

end TauCeti
