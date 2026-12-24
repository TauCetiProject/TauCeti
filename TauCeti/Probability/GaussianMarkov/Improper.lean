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
import TauCeti.Probability.GaussianMarkov.FullConditional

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
