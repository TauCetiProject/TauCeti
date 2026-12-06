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

## Main definitions

* `Matrix.pseudoDet Q`: the generalized determinant `|Q|*`, up to the sign `(−1)^{n − m}` the
  trailing coefficient of the characteristic polynomial of `Q`, whose trailing degree is `m`.
* `TauCeti.improperDensity μ Q`: the improper density
  `(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)`, `r = rank Q`.

## Main results

* `Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues`: for symmetric `Q`, `|Q|*` is the product
  of the nonzero eigenvalues; `Matrix.PosSemidef.pseudoDet_pos`: it is positive for positive
  semidefinite `Q`;
  `Matrix.pseudoDet_zero`: `|0|* = 1`.
* `TauCeti.fullConditional_improperDensity`: for positive semidefinite `Q`, the full conditional
  at `i` is the density of `N(μ_i − Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij}(x_j − μ_j), Q_{ii}⁻¹)` (both sides
  are `0` if `Q_{ii} = 0`).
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

/-- **Full conditionals of an improper density**: for positive semidefinite `Q`, the full
conditional at `i` is the density of `N(μ_i − Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij}(x_j − μ_j), Q_{ii}⁻¹)`.
If `Q_{ii} = 0`, both sides are `0`: column `i` of `Q` vanishes, the normalizer is `∞`, and
Mathlib's Gaussian density of variance `0` is `0`. -/
theorem fullConditional_improperDensity (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {i : ι} (x : ι → ℝ) :
    fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) (improperDensity μ Q) i x =
      gaussianPDF (μ i - (Q i i)⁻¹ * ∑ j ∈ univ.erase i, Q i j * (x j - μ j))
        (Q i i)⁻¹.toNNReal := by
  rcases (hQ.diag_nonneg (i := i)).eq_or_lt with hi | hi
  · -- `Q_{ii} = 0`: column `i` vanishes, so the density is constant along the fibre.
    have hcol (j : ι) : Q j i = 0 := by
      simpa using congrFun ((hQ.dotProduct_mulVec_zero_iff (x := Pi.single i 1)).1
        (by simp [← hi])) j
    have hc (y : ℝ) : improperDensity μ Q (Function.update x i y) = improperDensity μ Q x := by
      rw [← improperDensity_add_of_mulVec_eq_zero μ hQ.isHermitian (v := Pi.single i (y - x i))
        (by ext j; simp [mulVec_single, hcol]) x]
      congr 1
      ext j
      by_cases hj : j = i <;> simp [hj]
    funext y
    simp_rw [fullConditional_def, siteNormalizer_def, ← hi, hc]
    rcases eq_or_ne (improperDensity μ Q x : ℝ≥0∞) 0 with h | h
    · simp [h]
    · simp [lintegral_const, ENNReal.mul_top h]
  set s := ∑ j ∈ univ.erase i, Q i j * (x j - μ j)
  set m := μ i - (Q i i)⁻¹ * s
  set v : ℝ≥0 := (Q i i)⁻¹.toNNReal
  have hv : (v : ℝ) = (Q i i)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hi.le)
  have hv0 : v ≠ 0 := by
    simpa [← NNReal.coe_ne_zero, hv] using (inv_pos.2 hi).ne'
  set A := Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0
  -- Completing the square in `x i`, the density along the fibre is `K` times the Gaussian.
  set K : ℝ := (2 * π) ^ (-(Q.rank : ℝ) / 2) * √(pseudoDet Q) * exp (-(A - s ^ 2 / Q i i) / 2) *
    √(2 * π * v) with hKdef
  have hK : 0 < K := by
    have h2 : 0 < 2 * π * v := by rw [hv]; positivity
    exact mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.2 hQ.pseudoDet_pos))
      (exp_pos _)) (Real.sqrt_pos.2 h2)
  have hfib (y : ℝ) :
      (improperDensity μ Q (Function.update x i y) : ℝ≥0∞) =
        ENNReal.ofReal K * gaussianPDF m v y := by
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul hK.le, improperDensity_def, ENNReal.ofNNReal_toNNReal,
      hQ.isHermitian.isSymm.update_sub_dotProduct_mulVec, gaussianPDFReal_def]
    congr 1
    have h2 : √(2 * π * v) ≠ 0 := (Real.sqrt_pos.2 (by rw [hv]; positivity)).ne'
    have hsq : -(A + 2 * (y - μ i) * s + Q i i * (y - μ i) ^ 2) / 2 =
        -(A - s ^ 2 / Q i i) / 2 + -(y - m) ^ 2 / (2 * v) := by
      simp only [hv, m]
      field_simp
      ring
    rw [hsq, exp_add, hKdef]
    field_simp
  funext y
  rw [fullConditional_def, siteNormalizer_def, hfib]
  simp_rw [hfib]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianPDF_eq_one m hv0,
    mul_one, mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hK).ne'
      ENNReal.ofReal_ne_top]

end TauCeti
