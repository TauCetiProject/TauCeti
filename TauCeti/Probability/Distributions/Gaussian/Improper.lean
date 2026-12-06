/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Matrix.PosDef

/-!
# Improper Gaussian densities

An improper Gaussian Markov random field on a finite set of sites `ι` has a positive
semidefinite precision matrix `Q` of rank `r < card ι`; it has no normalizable density, but the
improper density `(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)` still has proper full
conditionals and is invariant along the null space of `Q`. Here `|Q|*` is the generalized
determinant, the product of the nonzero eigenvalues of `Q`.

## Main definitions

* `TauCeti.pseudoDet Q`: the generalized determinant `|Q|*`, up to the sign `(−1)^{n − m}` the
  trailing coefficient of the characteristic polynomial of `Q`, whose trailing degree is `m`.
* `TauCeti.improperDensity μ Q`: the improper density
  `(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)`, `r = rank Q`.

## Main results

* `TauCeti.pseudoDet_eq_prod_eigenvalues`: for symmetric `Q`, `|Q|*` is the product of the
  nonzero eigenvalues; `TauCeti.pseudoDet_pos`: it is positive for positive semidefinite `Q`;
  `TauCeti.pseudoDet_zero`: `|0|* = 1`.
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

open Finset Matrix MeasureTheory Polynomial ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The generalized determinant -/

/-- The **generalized determinant** `|Q|*`, the product of the nonzero eigenvalues for a
symmetric matrix: up to sign, the lowest nonzero coefficient of the characteristic polynomial.
It is `1` for the zero matrix. -/
@[expose] def pseudoDet (Q : Matrix ι ι ℝ) : ℝ :=
  (-1) ^ (Fintype.card ι - Q.charpoly.natTrailingDegree) * Q.charpoly.trailingCoeff

/-- Unfolding `pseudoDet`. -/
theorem pseudoDet_def (Q : Matrix ι ι ℝ) :
    pseudoDet Q =
      (-1) ^ (Fintype.card ι - Q.charpoly.natTrailingDegree) * Q.charpoly.trailingCoeff :=
  (rfl)

/-- The generalized determinant of the zero matrix is `1`. -/
@[simp]
theorem pseudoDet_zero : pseudoDet (0 : Matrix ι ι ℝ) = 1 := by
  simp [pseudoDet_def, charpoly_zero, natTrailingDegree_X_pow, trailingCoeff_X_pow]

/-- For symmetric `Q`, the generalized determinant is the product of the nonzero eigenvalues. -/
theorem pseudoDet_eq_prod_eigenvalues {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) :
    pseudoDet Q = ∏ i with hQ.eigenvalues i ≠ 0, hQ.eigenvalues i := by
  set e := hQ.eigenvalues
  set s := univ.filter fun i ↦ ¬e i = 0
  set p : ℝ[X] := ∏ i ∈ s, (X - C (e i))
  -- The charpoly is `X ^ m p`, with `m` the number of zero eigenvalues and `p 0 ≠ 0`.
  have hp0 : p.coeff 0 = (-1) ^ #s * ∏ i ∈ s, e i := by
    simp [p, coeff_zero_eq_eval_zero, eval_prod, prod_neg]
  have hne : p.coeff 0 ≠ 0 := by
    rw [hp0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (prod_ne_zero_iff.2 fun i hi ↦ (mem_filter.1 hi).2)
  have hp : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hne)
  have hchar : Q.charpoly = X ^ #(univ.filter fun i ↦ e i = 0) * p := by
    rw [show Q.charpoly = ∏ i, (X - C (e i)) by simpa using hQ.charpoly_eq,
      ← prod_filter_mul_prod_filter_not univ fun i ↦ e i = 0]
    congr 1
    rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2, C_0, sub_zero], prod_const]
  have htc : (X ^ #(univ.filter fun i ↦ e i = 0) : ℝ[X]).trailingCoeff * p.trailingCoeff ≠ 0 := by
    rwa [trailingCoeff_X_pow, one_mul, trailingCoeff, hp]
  have hcard : Fintype.card ι - #(univ.filter fun i ↦ e i = 0) = #s := by
    rw [← card_univ, ← card_filter_add_card_filter_not fun i ↦ e i = 0]
    exact Nat.add_sub_cancel_left _ _
  rw [pseudoDet_def, hchar, natTrailingDegree_mul' htc, trailingCoeff_mul,
    natTrailingDegree_X_pow, hp, add_zero, hcard, trailingCoeff_X_pow, one_mul, trailingCoeff, hp,
    hp0, ← mul_assoc, ← mul_pow]
  norm_num [s]

/-- The generalized determinant of a positive semidefinite matrix is positive. -/
theorem pseudoDet_pos {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) : 0 < pseudoDet Q := by
  rw [pseudoDet_eq_prod_eigenvalues hQ.isHermitian]
  exact prod_pos fun i hi ↦ (hQ.eigenvalues_nonneg i).lt_of_ne (mem_filter.1 hi).2.symm

/-! ### The improper density -/

/-- The **improper Gaussian density** of rank `r = rank Q`,
`(2π)^{-r/2} (|Q|*)^{1/2} exp(−(x − μ)ᵀQ(x − μ)/2)`. -/
@[expose] def improperDensity (μ : ι → ℝ) (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ≥0 :=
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

/-- The quadratic form `(x − μ)ᵀQ(x − μ)` along the fibre at site `i`: with `a` the centred
configuration with `a i = 0` and `t = y − μ_i`, it is `aᵀQa + 2 t ∑_{j ≠ i} Q_{ij}(x_j − μ_j)
+ Q_{ii} t²`. -/
private theorem update_sub_dotProduct_mulVec {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (μ x : ι → ℝ) (i : ι) (y : ℝ) :
    (Function.update x i y - μ) ⬝ᵥ Q *ᵥ (Function.update x i y - μ) =
      Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0 +
        2 * (y - μ i) * ∑ j ∈ univ.erase i, Q i j * (x j - μ j) + Q i i * (y - μ i) ^ 2 := by
  set a := Function.update (x - μ) i 0
  have hupd : Function.update x i y - μ = a + Pi.single i (y - μ i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [a]
    · simp [a, hj]
  have hsa : (Q *ᵥ a) i = ∑ j ∈ univ.erase i, Q i j * (x j - μ j) := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
    simp only [a, Function.update_self, mul_zero, zero_add]
    exact sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hj), Pi.sub_apply]
  rw [hupd, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    hQ.isSymm.dotProduct_mulVec_comm (x := a) (y := Pi.single i (y - μ i)), single_dotProduct,
    single_dotProduct, hsa]
  simp only [mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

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
    rw [← NNReal.coe_ne_zero, hv]
    exact (inv_pos.2 hi).ne'
  set A := Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0
  -- Completing the square in `x i`, the density along the fibre is `K` times the Gaussian.
  set K : ℝ := (2 * π) ^ (-(Q.rank : ℝ) / 2) * √(pseudoDet Q) * exp (-(A - s ^ 2 / Q i i) / 2) *
    √(2 * π * v) with hKdef
  have hK : 0 < K := by
    have h2 : 0 < 2 * π * v := by rw [hv]; positivity
    exact mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (pseudoDet_pos hQ)))
      (exp_pos _)) (Real.sqrt_pos.2 h2)
  have hfib (y : ℝ) :
      (improperDensity μ Q (Function.update x i y) : ℝ≥0∞) =
        ENNReal.ofReal K * gaussianPDF m v y := by
    rw [gaussianPDF, ← ENNReal.ofReal_mul hK.le, improperDensity_def, ENNReal.ofReal,
      update_sub_dotProduct_mulVec hQ.isHermitian, gaussianPDFReal_def]
    congr 2
    have h2 : √(2 * π * v) ≠ 0 := (Real.sqrt_pos.2 (by rw [hv]; positivity)).ne'
    rw [hKdef, mul_assoc _ (√(2 * π * v)), ← mul_assoc (√(2 * π * v)), mul_inv_cancel₀ h2,
      one_mul, mul_assoc _ (rexp _) (rexp _), ← exp_add, hv]
    congr 2
    simp only [m]
    field_simp
    ring
  funext y
  rw [fullConditional_def, siteNormalizer_def, hfib]
  simp_rw [hfib]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianPDF_eq_one m hv0,
    mul_one, mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hK).ne'
      ENNReal.ofReal_ne_top]

end TauCeti
