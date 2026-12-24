/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.LinearAlgebra.Matrix.PseudoDet
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

/-!
# Improper Gaussian densities

An improper Gaussian Markov random field on a finite set of sites `ι` has a positive
semidefinite precision matrix `Q` of rank `r < card ι`; it has no normalizable density, but the
improper density `(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)` has Gaussian full
conditionals at every site `i` with `Q i i > 0` and is invariant along the null space of `Q`.
Here `|Q|*` is the generalized determinant, the product of the nonzero eigenvalues of `Q`.
It is defined as `Matrix.pseudoDet` in `TauCeti.LinearAlgebra.Matrix.PseudoDet`.

## Main definitions

* `TauCeti.improperDensity μ Q`: the improper density
  `(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)`, `r = rank Q`.

## Main results

* `TauCeti.fullConditional_exp_neg_dotProduct_mulVec_div_two`: for symmetric `Q`, the full
  conditional at `i` of `x ↦ exp (-(x - μ)ᵀ Q (x - μ) / 2)` is the density of
  `N(μ_i - Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij} (x_j - μ_j), Q_{ii}⁻¹)` when `Q_{ii} > 0`, and zero when
  `Q_{ii} ≤ 0`.
* `TauCeti.fullConditional_improperDensity`: for positive semidefinite `Q`, the full conditional
  at `i` with `Q_{ii} > 0` is the density of
  `N(μ_i − Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij}(x_j − μ_j), Q_{ii}⁻¹)`. If `Q_{ii} = 0`, the
  normalizer is infinite and both functions return zero by convention.
* `TauCeti.improperDensity_add_of_mulVec_eq_zero`: for symmetric `Q` and `Q v = 0`, the improper
  density is invariant under `x ↦ x + v`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Definition 3.2 and (3.18), p. 93, and p. 94.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The improper density -/

/-- The **improper Gaussian density** of rank `r = rank Q`,
`(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)`. -/
def improperDensity (μ : ι → ℝ) (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ≥0 :=
  ((2 * Real.pi) ^ (-(Q.rank : ℝ) / 2) * Real.sqrt (pseudoDet Q) *
    Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2)).toNNReal

/-- Unfolding `improperDensity`. -/
theorem improperDensity_def (μ : ι → ℝ) (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    improperDensity μ Q x = ((2 * Real.pi) ^ (-(Q.rank : ℝ) / 2) * Real.sqrt (pseudoDet Q) *
      Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2)).toNNReal :=
  (rfl)

/-- **Invariance along the null space**: for symmetric `Q` and `Q v = 0`, the improper density
is unchanged by adding `v`. -/
theorem improperDensity_add_of_mulVec_eq_zero (μ : ι → ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.IsHermitian) {v : ι → ℝ} (hv : Q *ᵥ v = 0) (x : ι → ℝ) :
    improperDensity μ Q (x + v) = improperDensity μ Q x := by
  -- The cross term `vᵀQ(x - μ)` vanishes by symmetry.
  have h : (x + v - μ) ⬝ᵥ Q *ᵥ (x + v - μ) = (x - μ) ⬝ᵥ Q *ᵥ (x - μ) := by
    rw [show x + v - μ = x - μ + v by abel, mulVec_add, hv, add_zero, add_dotProduct,
      hQ.isSymm.dotProduct_mulVec_comm (x := v), hv, dotProduct_zero, add_zero]
  rw [improperDensity_def, improperDensity_def, h]

private theorem siteNormalizer_exp_neg_quad_eq_top (μ : ι → ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (i : ι) (x : ι → ℝ) (hle : Q i i ≤ 0) :
    siteNormalizer (E := fun _ ↦ ℝ) (fun _ ↦ volume)
      (fun z ↦ (exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal) i x = ∞ := by
  set s := ∑ j ∈ univ.erase i, Q i j * (x j - μ j)
  set A := Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0
  let t : Set ℝ := if 0 ≤ s then Set.Iic (μ i) else Set.Ici (μ i)
  have htmeas : MeasurableSet t := by dsimp [t]; split_ifs <;> measurability
  have htvol : volume t = ∞ := by dsimp [t]; split_ifs <;> simp
  have hlow : ∀ y ∈ t, ENNReal.ofReal (exp (-A / 2)) ≤
      ((exp (-((Function.update x i y - μ) ⬝ᵥ Q *ᵥ (Function.update x i y - μ)) / 2)).toNNReal :
        ℝ≥0∞) := by
    intro y hy
    have hys : (y - μ i) * s ≤ 0 := by
      dsimp [t] at hy
      split_ifs at hy with hs
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hs
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hy) (le_of_not_ge hs)
    rw [ENNReal.ofNNReal_toNNReal]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    rw [hQ.update_sub_dotProduct_mulVec]
    nlinarith [sq_nonneg (y - μ i)]
  refine top_le_iff.1 <| calc
    ∞ = ENNReal.ofReal (exp (-A / 2)) * volume t := by
      rw [htvol, ENNReal.mul_top (ENNReal.ofReal_pos.2 (exp_pos _)).ne']
    _ = ∫⁻ _ in t, ENNReal.ofReal (exp (-A / 2)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in t, ((exp (-((Function.update x i y - μ) ⬝ᵥ Q *ᵥ
        (Function.update x i y - μ)) / 2)).toNNReal : ℝ≥0∞) := setLIntegral_mono' htmeas hlow
    _ ≤ _ := by
      rw [siteNormalizer_def]
      exact setLIntegral_le_lintegral t _

/-- **Full conditional of a quadratic exponential.** For a symmetric matrix `Q`, the full
conditional at site `i` of the unnormalized density `x ↦ exp (-(x - μ)ᵀ Q (x - μ) / 2)` against
Lebesgue measure is `gaussianPDF (μ i - (Q i i)⁻¹ ∑_{j ≠ i} Q i j (x j - μ j)) (Q i i)⁻¹.toNNReal`.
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

/-- **Full conditionals of an improper density**: for positive semidefinite `Q`, the full
conditional at `i` with `Q_{ii} > 0` is the density of
`N(μ_i − Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij}(x_j − μ_j), Q_{ii}⁻¹)`.
If `Q_{ii} = 0`, column `i` of `Q` vanishes and the normalizer is infinite. Both
`fullConditional` and Mathlib's `gaussianPDF` of variance `0` return zero by convention. -/
theorem fullConditional_improperDensity (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {i : ι} (x : ι → ℝ) :
    fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) (improperDensity μ Q) i x =
      gaussianPDF (μ i - (Q i i)⁻¹ * ∑ j ∈ univ.erase i, Q i j * (x j - μ j))
        (Q i i)⁻¹.toNNReal := by
  set c : ℝ≥0 := ((2 * π) ^ (-(Q.rank : ℝ) / 2) * √(pseudoDet Q)).toNNReal
  have hc_pos : 0 < (2 * π) ^ (-(Q.rank : ℝ) / 2) * √(pseudoDet Q) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 hQ.pseudoDet_pos)
  have hc : c ≠ 0 := (Real.toNNReal_pos.2 hc_pos).ne'
  have himp : improperDensity μ Q =
      c • fun z ↦ (exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal := by
    funext z
    simp only [improperDensity_def, Pi.smul_apply, smul_eq_mul, c,
      ← Real.toNNReal_mul hc_pos.le]
  rw [himp, fullConditional_smul hc]
  exact fullConditional_exp_neg_dotProduct_mulVec_div_two μ hQ.isHermitian.isSymm i x

end TauCeti
