/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Coordinate
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Normalization
import TauCeti.Probability.GaussianMarkov.Improper
import TauCeti.Probability.MarkovRandomField.Brook

/-!
# Gaussian conditional autoregressions

A Gaussian conditional autoregression on a finite set of sites `S` specifies real-valued full
conditionals with respect to Lebesgue measure of the form

`x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`,

where `C` is a real matrix with zero diagonal and `κ` is a vector of positive conditional
variances. Writing `M = diag(κ)` and `Q = M⁻¹ (I - C)`, such full conditionals arise from a
joint probability density exactly when the symmetry condition `C i j κ j = C j i κ i` holds for
all sites and `Q` is positive definite, in which case the density is necessarily
`TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ M)`, the Lebesgue density of `N(μ, (I - C)⁻¹ M)`
when `Q` is positive definite.

This file formalizes Gaussian conditional specifications (`TauCeti.HasGaussianFullConditionals`),
proves that `TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ M)` satisfies the prescribed full
conditionals when `Q` is positive definite, proves Besag's converse that any probability density
with those full conditionals satisfies the symmetry and positive-definiteness conditions and equals
`TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ M)`, and gives an eigenvalue criterion for
positive definiteness under symmetry.

## Main definitions

* `TauCeti.HasGaussianFullConditionals`: the predicate that every single-site full conditional of
  a density against Lebesgue measure equals `gaussianPDF` with prescribed mean coefficients `C` and
  variances `κ` (the Gaussian density when `κ i ≠ 0`, and zero when `κ i = 0`).

## Main results

* `TauCeti.hasGaussianFullConditionals_gaussianDensity`: if `Q = diag(κ)⁻¹ (I - C)` is positive
  definite and `C` has zero diagonal, then
  `TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ diag(κ))` has the prescribed Gaussian full
  conditionals. Together with `Matrix.posDef_inv_diagonal_mul_iff` and
  `TauCeti.Probability.withDensity_gaussianDensity`, this identifies the weighted Lebesgue measure
  with `TauCeti.Probability.gaussianLaw μ ((I - C)⁻¹ diag(κ))`.
* `TauCeti.eq_gaussianDensity_of_hasGaussianFullConditionals`: a probability density with these
  Gaussian full conditionals satisfies `C i j κ j = C j i κ i`, has positive definite
  `Q = diag(κ)⁻¹ (I - C)`, and equals `TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ diag(κ))`.
* `TauCeti.posDef_iff_forall_hasEigenvalue_pos`: under the symmetry condition,
  `diag(κ)⁻¹ (I - C)` is positive definite if and only if every real eigenvalue of `I - C` is
  positive.

## References

* J. Besag, *Spatial interaction and the statistical analysis of lattice systems*, J. Roy.
  Statist. Soc. Ser. B 36 (1974), 192–236, (4.9)–(4.11), p. 201.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (1.25)–(1.26),
  pp. 35–36.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press, 2019,
  Example 3.2, p. 50; Example 3.4, p. 51; Definition 3.3, p. 52.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped ENNReal NNReal

variable {S : Type*}

namespace TauCeti

variable [Fintype S] [DecidableEq S]

/-! ### Gaussian full conditionals -/

/-- A density `π : (S → ℝ) → ℝ≥0` has **Gaussian full conditionals** with mean `μ`, regression
coefficients `C`, and conditional variances `κ` if at every site `i` and configuration `x`, the
pointwise full conditional against Lebesgue measure equals
`gaussianPDF (μ i + ∑_{j ≠ i} C i j (x j - μ j)) (κ i)`. When `κ i ≠ 0`, this is the Lebesgue
density of `N(μ i + ∑_{j ≠ i} C i j (x j - μ j), κ i)`; at `κ i = 0`, `gaussianPDF` is the zero
function. -/
def HasGaussianFullConditionals (π : (S → ℝ) → ℝ≥0) (μ : S → ℝ) (C : Matrix S S ℝ)
    (κ : S → ℝ≥0) : Prop :=
  ∀ i x, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
    gaussianPDF (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j)) (κ i)

/-- Unfolding characterization of `TauCeti.HasGaussianFullConditionals`. -/
theorem hasGaussianFullConditionals_iff {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ} {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} :
    HasGaussianFullConditionals π μ C κ ↔
      ∀ i x, fullConditional (E := fun _ ↦ ℝ) (fun _ ↦ volume) π i x =
        gaussianPDF (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j)) (κ i) :=
  Iff.rfl

/-- Multiplying a density by a nonzero constant preserves its Gaussian full conditionals. -/
@[simp]
theorem hasGaussianFullConditionals_smul_iff {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ} {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} {c : ℝ≥0} (hc : c ≠ 0) :
    HasGaussianFullConditionals (c • π) μ C κ ↔ HasGaussianFullConditionals π μ C κ := by
  simp only [hasGaussianFullConditionals_iff, fullConditional_smul hc]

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

/-- Difference of log densities along a single-site fibre for a density with Gaussian full
conditionals. -/
theorem HasGaussianFullConditionals.log_update_sub_log_update {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i : S} (hκ : κ i ≠ 0) (x : S → ℝ) (a b : ℝ) :
    Real.log (π (Function.update x i a)) - Real.log (π (Function.update x i b)) =
      ((b - (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j))) ^ 2 -
        (a - (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j))) ^ 2) / (2 * (κ i : ℝ)) := by
  have hlog := log_fullConditional_div_fullConditional
    (h.siteNormalizer_ne_zero hκ x) (h.siteNormalizer_ne_top hκ x)
    (h.apply_ne_zero hκ (Function.update x i a))
    (h.apply_ne_zero hκ (Function.update x i b))
  rw [← hlog, h i x, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos _ _ _ hκ).ne' (gaussianPDFReal_pos _ _ _ hκ).ne',
    TauCeti.Probability.log_gaussianPDFReal, TauCeti.Probability.log_gaussianPDFReal]
  ring

private theorem HasGaussianFullConditionals.log_update_update_sub_log {π : (S → ℝ) → ℝ≥0}
    {μ : S → ℝ} {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i j : S} (hκi : κ i ≠ 0) (hκj : κ j ≠ 0) (hij : i ≠ j) :
    Real.log (π (Function.update (Function.update μ i (μ i + 1)) j (μ j + 1))) -
        Real.log (π μ) =
      ((0 - C j i) ^ 2 - (1 - C j i) ^ 2) / (2 * (κ j : ℝ)) +
        (0 ^ 2 - 1 ^ 2) / (2 * (κ i : ℝ)) := by
  set x₁ : S → ℝ := Function.update μ i (μ i + 1)
  have hμ_sum : ∑ l ∈ Finset.univ.erase i, C i l * (μ l - μ l) = 0 := by simp
  have hx₁_sum : ∑ l ∈ Finset.univ.erase j, C j l * (x₁ l - μ l) = C j i := by
    rw [Finset.sum_eq_single i]
    · simp [x₁]
    · intro l _ hli
      simp [x₁, hli]
    · intro hi
      exact (hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).elim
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
  have hsum : ∑ j ∈ Finset.univ.erase i,
        ((diagonal fun j ↦ (κ j : ℝ))⁻¹ * (1 - C)) i j * (x j - μ j) =
      -(κ i : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inv_diagonal_of_ne_zero hκr, diagonal_mul, Matrix.sub_apply,
      one_apply_ne (Finset.ne_of_mem_erase hj).symm, zero_sub, Pi.inv_apply]
    ring
  rw [hdiag, hsum, inv_inv, Real.toNNReal_coe]
  congr 1
  field_simp [hκr i]
  ring

/-- **Quadratic form of a density with Gaussian full conditionals.** If `π` has Gaussian full
conditionals with coefficients `C` (zero diagonal) and nonzero variances `κ`, then
`π x = π μ * exp (-((x - μ)ᵀ Q (x - μ)) / 2)` for every `x`, where `Q = diag(κ)⁻¹ (I - C)`. -/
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
    (isHermitian_inv_diagonal_mul hκr fun i j hij ↦ by
      simp [one_apply_ne hij, one_apply_ne hij.symm, h.mul_eq_mul (hκ i) (hκ j)]).isSymm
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

/-! ### Conditional autoregression and Besag's converse -/

/-- **Conditional autoregression.** If `Q = diag(κ)⁻¹ (I - C)` is positive definite and `C` has
zero diagonal, then `TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ diag(κ))` has the Gaussian
full conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`. Combined with
`Matrix.posDef_inv_diagonal_mul_iff` and `TauCeti.Probability.withDensity_gaussianDensity`, this
identifies Lebesgue measure weighted by this density with
`TauCeti.Probability.gaussianLaw μ ((I - C)⁻¹ diag(κ))`. -/
theorem hasGaussianFullConditionals_gaussianDensity (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) :
    HasGaussianFullConditionals
      (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))) μ C κ := by
  have hκr : ∀ i, (κ i : ℝ) ≠ 0 := ne_zero_of_posDef_inv_diagonal_mul hQ
  have hκ : ∀ i, κ i ≠ 0 := fun i ↦ NNReal.coe_ne_zero.mp (hκr i)
  set Q : Matrix S S ℝ := (diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)
  have hV : (1 - C)⁻¹ * diagonal (fun i ↦ (κ i : ℝ)) = Q⁻¹ :=
    (inv_inv_diagonal_mul (fun i ↦ (hκr i).isUnit) (1 - C)).symm
  set pref : ℝ := (2 * Real.pi) ^ (-(Fintype.card S : ℝ) / 2) * Q⁻¹.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < Q⁻¹.det := hQ.inv.det_pos
  have hpref_pos : 0 < pref := by positivity
  set c : ℝ≥0 := pref.toNNReal
  have hc : c ≠ 0 := (Real.toNNReal_pos.2 hpref_pos).ne'
  have heq : gaussianDensity μ Q⁻¹ =
      c • fun z ↦ (Real.exp (-((z - μ) ⬝ᵥ Q *ᵥ (z - μ)) / 2)).toNNReal := by
    funext z
    apply NNReal.coe_injective
    rw [coe_gaussianDensity_inv μ hQ.det_pos.ne' z, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hpref_pos.le, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  rw [hV, heq, hasGaussianFullConditionals_smul_iff hc]
  exact hasGaussianFullConditionals_exp_neg_quad μ hκ hC hQ.isHermitian.isSymm

/-- **Besag's Gaussian conditional specification theorem (converse).** A probability density on
`S → ℝ` with Gaussian full conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`
satisfies the symmetry condition `C i j κ j = C j i κ i`, has positive definite precision matrix
`diag(κ)⁻¹ (I - C)`, and equals `TauCeti.Probability.gaussianDensity μ ((I - C)⁻¹ diag(κ))`
everywhere. -/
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
    isHermitian_inv_diagonal_mul hκr fun i j hij ↦ by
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
  rw [hexp x, hc, hVeq, coe_gaussianDensity_inv μ hQ.det_pos.ne' x]

/-! ### Eigenvalue criterion -/

/-- **Eigenvalue criterion for conditional autoregressions.** Let `κ > 0` and let `C` satisfy the
symmetry condition `C i j κ j = C j i κ i`. Then `diag(κ)⁻¹ (I - C)` is positive definite if and
only if every real eigenvalue of `I - C` is positive. No condition on the diagonal of `C` is
needed. -/
theorem posDef_iff_forall_hasEigenvalue_pos {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, 0 < κ i) (hsymm : ∀ i j, C i j * κ j = C j i * κ i) :
    ((diagonal κ)⁻¹ * (1 - C)).PosDef ↔
      ∀ r : ℝ, Module.End.HasEigenvalue (toLin' (1 - C)) r → 0 < r := by
  have hH : ((diagonal κ)⁻¹ * (1 - C)).IsHermitian :=
    isHermitian_inv_diagonal_mul (fun i ↦ (hκ i).ne') fun i j hij ↦ by
      simp [one_apply_ne hij, one_apply_ne hij.symm, hsymm i j]
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin]
  exact posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos hκ hH

end TauCeti
