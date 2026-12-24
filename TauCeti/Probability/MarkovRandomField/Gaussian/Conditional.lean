/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Coordinate
public import TauCeti.Probability.GaussianMarkov.Improper
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Normalization
import TauCeti.Probability.GaussianMarkov.FullConditional
import TauCeti.Probability.MarkovRandomField.Brook

/-!
# Gaussian conditional specifications

A Gaussian conditional autoregression on a finite set of sites `S` prescribes the full
conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)` with regression
coefficients `C` (zero diagonal) and conditional variances `κ`. With `M = diag(κ)` and the
precision matrix `Q = M⁻¹ (1 - C)`, the joint law `N(μ, (1 - C)⁻¹ M)` has exactly these full
conditionals whenever `Q` is positive definite: then `(1 - C)⁻¹ M = Q⁻¹`, and completing the
square in `x_i` gives conditional precision `Q_{ii} = κ_i⁻¹` and conditional mean
`μ_i - Q_{ii}⁻¹ ∑_{j ≠ i} Q_{ij} (x_j - μ_j)`. The completion of the square is
`TauCeti.fullConditional_improperDensity`, since for positive definite `Q` the improper density
of `Q` is the Gaussian density of covariance `Q⁻¹`. Conversely, Besag's Gaussian conditional
specification theorem shows that when `C` has zero diagonal and `κ i > 0` at every site, any
probability density with those Gaussian full conditionals satisfies the symmetry condition
`C_{ij} κ_j = C_{ji} κ_i`, has positive definite precision matrix `Q = M⁻¹ (1 - C)`, and equals
`gaussianDensity μ ((1 - C)⁻¹ M)` everywhere.

## Main definitions

* `TauCeti.gaussianDensity μ V`: the density of `N(μ, V)` on `S → ℝ`, as a function with values
  in `ℝ≥0`.
* `TauCeti.HasGaussianFullConditionals π μ C κ`: the full conditionals of `π` with respect to
  Lebesgue measure are `N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)`.

## Main results

* `TauCeti.gaussianDensity_inv_eq_improperDensity`: for invertible `Q`, the Gaussian
  density of covariance `Q⁻¹` is the improper density of precision `Q`.
* `TauCeti.withDensity_gaussianDensity`: for positive definite `V`, Lebesgue measure with density
  `gaussianDensity μ V` is the Gaussian law `N(μ, V)`.
* `TauCeti.hasGaussianFullConditionals_gaussianDensity`: **conditional autoregression**; if
  `C` has zero diagonal and `diag(κ)⁻¹ (1 - C)` is positive definite, then `N(μ, (1 - C)⁻¹ diag(κ))`
  has the Gaussian full conditionals with coefficients `C` and variances `κ`, and its density is
  that of Mathlib's `multivariateGaussian` read in coordinates.
* `TauCeti.eq_gaussianDensity_of_hasGaussianFullConditionals`: **Besag's Gaussian conditional
  specification theorem (converse)**; if `C` has zero diagonal and `0 < κ i` at every site, then
  any probability density with these Gaussian full conditionals satisfies `C_{ij} κ_j = C_{ji} κ_i`,
  has positive definite `diag(κ)⁻¹ (1 - C)`, and equals `gaussianDensity μ ((1 - C)⁻¹ diag(κ))`
  everywhere.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, (4.9)–(4.11), p. 201.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (1.25)–(1.26),
  pp. 35–36.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The density of the Gaussian law `N(μ, V)` on `S → ℝ` with respect to Lebesgue measure: Tau
Ceti's multivariate Gaussian density read in coordinates. It is a density of `N(μ, V)` only for
positive definite `V` (`TauCeti.withDensity_gaussianDensity`). -/
def gaussianDensity (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) : ℝ≥0 :=
  (Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V (WithLp.toLp 2 x)).toNNReal

/-- Unfolding `gaussianDensity`. -/
theorem gaussianDensity_def (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) :
    gaussianDensity μ V x =
      (Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V (WithLp.toLp 2 x)).toNNReal :=
  (rfl)

/-- For invertible `Q`, the Gaussian density of covariance `Q⁻¹` is the improper density of
precision `Q`: the rank of `Q` is the number of sites and its generalized determinant is its
determinant. If `det Q < 0`, both sides are zero, since `√(det Q)` and the real power
`(det Q⁻¹)^{-1/2}` are zero by convention. -/
theorem gaussianDensity_inv_eq_improperDensity (μ : S → ℝ) {Q : Matrix S S ℝ}
    (hQ : Q.det ≠ 0) : gaussianDensity μ Q⁻¹ = improperDensity μ Q := by
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hrank : Q.rank = Fintype.card S := rank_of_isUnit Q ((isUnit_iff_isUnit_det Q).2 hunit)
  -- `(det Q⁻¹)^{-1/2} = (det Q)^{1/2}`, both sides vanishing when `det Q < 0`
  have hpow : Q⁻¹.det ^ (-(1 : ℝ) / 2) = Real.sqrt (pseudoDet Q) := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', pseudoDet_eq_det hQ, ← Real.inv_sqrt_eq_rpow,
      Real.sqrt_inv, inv_inv]
  funext x
  rw [gaussianDensity_def, improperDensity_def, Probability.multivariateGaussianPDFReal_toLp,
    nonsing_inv_nonsing_inv Q hunit, hrank, hpow]

/-- For positive definite `V`, Lebesgue measure on `S → ℝ` with density `gaussianDensity μ V` is
the Gaussian law `N(μ, V)`, Mathlib's `multivariateGaussian` read in coordinates. -/
theorem withDensity_gaussianDensity (μ : S → ℝ) {V : Matrix S S ℝ} (hV : V.PosDef) :
    (volume : Measure (S → ℝ)).withDensity (fun x ↦ (gaussianDensity μ V x : ℝ≥0∞)) =
      Probability.gaussianLaw μ V := by
  simp_rw [Probability.gaussianLaw_eq_withDensity μ hV, gaussianDensity_def,
    ENNReal.ofNNReal_toNNReal, Probability.multivariateGaussianPDFReal_toLp]

/-- `π` has the **Gaussian full conditionals**
`x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)` with respect to Lebesgue measure. -/
def HasGaussianFullConditionals (π : (S → ℝ) → ℝ≥0) (μ : S → ℝ) (C : Matrix S S ℝ)
    (κ : S → ℝ≥0) : Prop :=
  ∀ i x, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
    gaussianPDF (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j)) (κ i)

/-- Unfolding `HasGaussianFullConditionals`. -/
theorem hasGaussianFullConditionals_iff {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ} {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} :
    HasGaussianFullConditionals π μ C κ ↔ ∀ i x,
      fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
        gaussianPDF (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j)) (κ i) :=
  Iff.rfl

/-- **Conditional autoregression.** If `C` has zero diagonal and the precision matrix
`diag(κ)⁻¹ (1 - C)` is positive definite, then the law `N(μ, (1 - C)⁻¹ diag(κ))` has the Gaussian
full conditionals with coefficients `C` and variances `κ`, and Lebesgue measure with its density
is the image of Mathlib's `multivariateGaussian` under `WithLp.ofLp`. Positive definiteness forces
every `κ i` to be positive. -/
theorem hasGaussianFullConditionals_gaussianDensity (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) :
    HasGaussianFullConditionals
        (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))) μ C κ ∧
      (volume : Measure (S → ℝ)).withDensity
          (fun x ↦ (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ)) x : ℝ≥0∞)) =
        (multivariateGaussian (WithLp.toLp 2 μ)
          ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))).map WithLp.ofLp := by
  set Q := (diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C) with hQdef
  -- A zero variance would make `diag(κ)` singular, its inverse zero, and `Q` zero.
  have hκ (i : S) : (κ i : ℝ) ≠ 0 := by
    intro h0
    have hsing : ¬IsUnit (diagonal fun i ↦ (κ i : ℝ)).det :=
      fun h ↦ (isUnit_det_diagonal_iff.1 h i).ne_zero h0
    simpa [hQdef, nonsing_inv_apply_not_isUnit _ hsing] using hQ.diag_pos (i := i)
  have hMunit : IsUnit (diagonal fun i ↦ (κ i : ℝ)).det :=
    isUnit_det_diagonal_iff.2 fun i ↦ (hκ i).isUnit
  have hV : (1 - C)⁻¹ * diagonal (fun i ↦ (κ i : ℝ)) = Q⁻¹ := by
    rw [hQdef, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit]
  have hentry (i j : S) : Q i j = (κ i : ℝ)⁻¹ * (1 - C) i j := by
    rw [hQdef, inv_diagonal_of_ne_zero hκ, diagonal_mul, Pi.inv_apply]
  rw [hV]
  refine ⟨fun i x ↦ ?_, by rw [withDensity_gaussianDensity μ hQ.inv, Probability.gaussianLaw_def]⟩
  rw [gaussianDensity_inv_eq_improperDensity μ hQ.det_pos.ne',
    fullConditional_improperDensity μ hQ.posSemidef, hentry, Matrix.sub_apply, one_apply_eq, hC,
    sub_zero, mul_one, inv_inv, Real.toNNReal_coe]
  congr 1
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hentry, Matrix.sub_apply, one_apply_ne (Finset.ne_of_mem_erase hj).symm]
  field_simp [hκ i]
  ring

/-! ### Besag's converse -/

/-- A density with a nondegenerate Gaussian full conditional at site `i` has nonzero normalizer
at every configuration. -/
theorem HasGaussianFullConditionals.siteNormalizer_ne_zero {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i : S} (hκ : κ i ≠ 0) (x : S → ℝ) :
    siteNormalizer (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x ≠ 0 := by
  intro hz
  have hval := congrFun (h i x) (x i)
  rw [fullConditional_def, hz] at hval
  by_cases hnum : (π (Function.update x i (x i)) : ℝ≥0∞) = 0
  · rw [hnum, ENNReal.zero_div] at hval
    exact (gaussianPDF_pos _ hκ (x i)).ne' hval.symm
  · rw [ENNReal.div_zero hnum] at hval
    exact gaussianPDF_ne_top hval.symm

/-- A density with a nondegenerate Gaussian full conditional at site `i` has finite normalizer
at every configuration. -/
theorem HasGaussianFullConditionals.siteNormalizer_ne_top {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i : S} (hκ : κ i ≠ 0) (x : S → ℝ) :
    siteNormalizer (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x ≠ ∞ := by
  intro htop
  have hval := congrFun (h i x) (x i)
  rw [fullConditional_def, htop, ENNReal.div_top] at hval
  exact (gaussianPDF_pos _ hκ (x i)).ne' hval.symm

/-- A density with a nondegenerate Gaussian full conditional at site `i` is everywhere positive. -/
theorem HasGaussianFullConditionals.apply_ne_zero {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i : S} (hκ : κ i ≠ 0) (x : S → ℝ) : π x ≠ 0 := by
  intro h0
  have hval := congrFun (h i x) (x i)
  rw [fullConditional_def, Function.update_eq_self, h0, ENNReal.coe_zero, ENNReal.zero_div] at hval
  exact (gaussianPDF_pos _ hκ (x i)).ne' hval.symm

/-- If `π` has Gaussian full conditionals and `κ i ≠ 0`, then along the single-site fibre at `i`,
`log (π (Function.update x i a)) - log (π (Function.update x i b)) =`
`((b - m) ^ 2 - (a - m) ^ 2) / (2 * κ i)`, where `m = μ i + ∑_{j ≠ i} C i j (x j - μ j)` is the
conditional mean. -/
theorem HasGaussianFullConditionals.log_update_sub_log_update {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i : S} (hκ : κ i ≠ 0) (x : S → ℝ) (a b : ℝ) :
    Real.log (π (Function.update x i a)) - Real.log (π (Function.update x i b)) =
      ((b - (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j))) ^ 2 -
        (a - (μ i + ∑ j ∈ univ.erase i, C i j * (x j - μ j))) ^ 2) / (2 * (κ i : ℝ)) := by
  have hlog := log_fullConditional_div_fullConditional
    (h.siteNormalizer_ne_zero hκ x) (h.siteNormalizer_ne_top hκ x)
    (h.apply_ne_zero hκ (Function.update x i a))
    (h.apply_ne_zero hκ (Function.update x i b))
  rw [← hlog, h i x, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos _ _ _ hκ).ne' (gaussianPDFReal_pos _ _ _ hκ).ne',
    Probability.log_gaussianPDFReal, Probability.log_gaussianPDFReal]
  ring

private theorem HasGaussianFullConditionals.log_update_update_sub_log {π : (S → ℝ) → ℝ≥0}
    {μ : S → ℝ} {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i j : S} (hκi : κ i ≠ 0) (hκj : κ j ≠ 0) (hij : i ≠ j) :
    Real.log (π (Function.update (Function.update μ i (μ i + 1)) j (μ j + 1))) -
        Real.log (π μ) =
      ((0 - C j i) ^ 2 - (1 - C j i) ^ 2) / (2 * (κ j : ℝ)) +
        (0 ^ 2 - 1 ^ 2) / (2 * (κ i : ℝ)) := by
  set x₁ : S → ℝ := Function.update μ i (μ i + 1)
  have hμ_sum : ∑ l ∈ univ.erase i, C i l * (μ l - μ l) = 0 := by simp
  have hx₁_sum : ∑ l ∈ univ.erase j, C j l * (x₁ l - μ l) = C j i := by
    rw [sum_eq_single i]
    · simp [x₁]
    · intro l _ hli
      simp [x₁, hli]
    · intro hi
      exact (hi (mem_erase.mpr ⟨hij, mem_univ i⟩)).elim
  have h1 := h.log_update_sub_log_update hκj x₁ (μ j + 1) (μ j)
  have h2 := h.log_update_sub_log_update hκi μ (μ i + 1) (μ i)
  have hx₁_j : Function.update x₁ j (μ j) = x₁ := by
    rw [show μ j = x₁ j by simp [x₁, hij.symm], Function.update_eq_self]
  rw [hx₁_j, hx₁_sum, show μ j - (μ j + C j i) = 0 - C j i by ring,
    show μ j + 1 - (μ j + C j i) = 1 - C j i by ring] at h1
  rw [Function.update_eq_self, hμ_sum, show μ i - (μ i + 0) = 0 by ring,
    show μ i + 1 - (μ i + 0) = 1 by ring] at h2
  linarith

/-- **Symmetry of Gaussian conditional specifications.** If `π` has Gaussian full conditionals
with coefficients `C` and variances `κ`, then `C i j * κ j = C j i * κ i` at any sites `i`, `j`
with nonzero conditional variances. -/
theorem HasGaussianFullConditionals.mul_eq_mul {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i j : S} (hκi : κ i ≠ 0) (hκj : κ j ≠ 0) :
    C i j * (κ j : ℝ) = C j i * (κ i : ℝ) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  -- Compare the two two-site update paths from `μ`.
  have hp₁ := h.log_update_update_sub_log hκi hκj hij
  have hp₂ := h.log_update_update_sub_log hκj hκi hij.symm
  rw [Function.update_comm hij.symm (μ j + 1) (μ i + 1) μ] at hp₂
  have hκi' : (κ i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hκi
  have hκj' : (κ j : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hκj
  have heq := hp₁.symm.trans hp₂
  field_simp [hκi', hκj'] at heq
  linarith

private theorem hasGaussianFullConditionals_exp_neg_quad (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hκ : ∀ i, κ i ≠ 0) (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).IsSymm) :
    HasGaussianFullConditionals
      (fun z ↦ (Real.exp (-((z - μ) ⬝ᵥ
        ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)) *ᵥ (z - μ)) / 2)).toNNReal) μ C κ := by
  have hκr : ∀ i, (κ i : ℝ) ≠ 0 := fun i ↦ NNReal.coe_ne_zero.mpr (hκ i)
  intro i x
  rw [fullConditional_exp_neg_dotProduct_mulVec_div_two μ hQ i x]
  have hdiag : ((diagonal fun j ↦ (κ j : ℝ))⁻¹ * (1 - C)) i i = (κ i : ℝ)⁻¹ := by
    rw [inv_diagonal_of_ne_zero hκr, diagonal_mul, Matrix.sub_apply, one_apply_eq, hC i, sub_zero,
      mul_one, Pi.inv_apply]
  have hsum : ∑ j ∈ univ.erase i,
        ((diagonal fun j ↦ (κ j : ℝ))⁻¹ * (1 - C)) i j * (x j - μ j) =
      -(κ i : ℝ)⁻¹ * ∑ j ∈ univ.erase i, C i j * (x j - μ j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [inv_diagonal_of_ne_zero hκr, diagonal_mul, Matrix.sub_apply,
      one_apply_ne (ne_of_mem_erase hj).symm, zero_sub, Pi.inv_apply]
    ring
  rw [hdiag, hsum, inv_inv, Real.toNNReal_coe]
  congr 1
  field_simp [hκr i]
  ring

/-- **Quadratic form of a density with Gaussian full conditionals.** If `π` has Gaussian full
conditionals with coefficients `C` (zero diagonal) and nonzero variances `κ`, then
`π x = π μ * exp (-((x - μ)ᵀ Q (x - μ)) / 2)` for every `x`, where `Q = diag(κ)⁻¹ (1 - C)`. -/
theorem HasGaussianFullConditionals.eq_mul_exp {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    (hκ : ∀ i, κ i ≠ 0) (hC : ∀ i, C i i = 0) (x : S → ℝ) :
    (π x : ℝ) = (π μ : ℝ) *
      Real.exp (-((x - μ) ⬝ᵥ ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)) *ᵥ (x - μ)) / 2) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨i₀⟩⟩
  · have hx : x = μ := Subsingleton.elim x μ
    subst hx
    simp
  have hκr : ∀ i, (κ i : ℝ) ≠ 0 := fun i ↦ NNReal.coe_ne_zero.mpr (hκ i)
  set Q : Matrix S S ℝ := (diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)
  have hQsymm : Q.IsSymm :=
    isSymm_inv_diagonal_mul hκr fun i j hij ↦ by
      simp [one_apply_ne hij, one_apply_ne hij.symm, h.mul_eq_mul (hκ i) (hκ j)]
  set π' : (S → ℝ) → ℝ≥0 := fun z ↦ (Real.exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal
  have hπ' : HasGaussianFullConditionals π' μ C κ :=
    hasGaussianFullConditionals_exp_neg_quad μ hκ hC hQsymm
  have hmul : π' x * π μ = π x * π' μ :=
    mul_eq_mul_of_fullConditional_eq_piecewise
      (fun _ ↦ h.apply_ne_zero (hκ i₀) _)
      (fun _ i ↦ ⟨h.siteNormalizer_ne_zero (hκ i) _, h.siteNormalizer_ne_top (hκ i) _⟩)
      (fun i z ↦ (h i z).trans (hπ' i z).symm)
  have hπ'μ : π' μ = 1 := by simp [π']
  rw [hπ'μ, mul_one] at hmul
  have hreal := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hmul.symm
  simpa [π', Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm] using hreal

/-- **Besag's Gaussian conditional specification theorem (converse).** Let `C` have zero diagonal
and let `0 < κ i` at every site `i`. A probability density on `S → ℝ` with Gaussian full
conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C_{ij} (x_j - μ_j), κ_i)` satisfies the symmetry
condition `C_{ij} κ_j = C_{ji} κ_i`, has positive definite precision matrix `diag(κ)⁻¹ (1 - C)`,
and equals `TauCeti.gaussianDensity μ ((1 - C)⁻¹ diag(κ))` everywhere. -/
theorem eq_gaussianDensity_of_hasGaussianFullConditionals {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (hκ : ∀ i, 0 < κ i) (hC : ∀ i, C i i = 0)
    (hmass : ∫⁻ x, (π x : ℝ≥0∞) = 1) (h : HasGaussianFullConditionals π μ C κ) :
    (∀ i j, C i j * (κ j : ℝ) = C j i * (κ i : ℝ)) ∧
      ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef ∧
      π = gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ)) := by
  have hκ' : ∀ i, κ i ≠ 0 := fun i ↦ (hκ i).ne'
  have hκr : ∀ i, (κ i : ℝ) ≠ 0 := fun i ↦ NNReal.coe_ne_zero.mpr (hκ' i)
  have hsymm : ∀ i j, C i j * (κ j : ℝ) = C j i * (κ i : ℝ) :=
    fun i j ↦ h.mul_eq_mul (hκ' i) (hκ' j)
  set Q : Matrix S S ℝ := (diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)
  have hQherm : Q.IsHermitian :=
    isHermitian_iff_isSymm.2 <| isSymm_inv_diagonal_mul hκr fun i j hij ↦ by
      simp [one_apply_ne hij, one_apply_ne hij.symm, hsymm i j]
  have hexp (x : S → ℝ) : (π x : ℝ) = (π μ : ℝ) * Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2) :=
    h.eq_mul_exp hκ' hC x
  have hmass' :
      ∫⁻ x, ENNReal.ofReal ((π μ : ℝ) * Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2)) = 1 := by
    rw [← hmass]
    exact lintegral_congr fun x ↦ by rw [← hexp x, ENNReal.ofReal_coe_nnreal]
  obtain ⟨hQ, hc⟩ :=
    (hQherm.lintegral_ofReal_mul_exp_neg_dotProduct_mulVec_div_two_eq_one_iff μ (π μ)).1 hmass'
  have hVeq : (1 - C)⁻¹ * diagonal (fun i ↦ (κ i : ℝ)) = Q⁻¹ :=
    (inv_inv_diagonal_mul (fun i ↦ (hκr i).isUnit) (1 - C)).symm
  refine ⟨hsymm, hQ, funext fun x ↦ NNReal.coe_injective ?_⟩
  rw [hexp x, hc, hVeq, gaussianDensity_def,
    Real.coe_toNNReal _ (Probability.multivariateGaussianPDFReal_nonneg _ _ _),
    Probability.multivariateGaussianPDFReal_toLp, nonsing_inv_nonsing_inv Q hQ.det_pos.ne'.isUnit]

end TauCeti
