/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Normalization

/-!
# Gaussian conditional autoregressions

A Gaussian conditional autoregression on a finite set of sites `S` specifies real-valued full
conditionals with respect to Lebesgue measure of the form

`x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`,

where `C` is a real matrix with zero diagonal and `κ` is a vector of positive conditional
variances. Writing `M = diag(κ)` and `Q = M⁻¹ (I - C)`, such full conditionals arise from a
joint probability density exactly when the symmetry condition `C i j κ j = C j i κ i` holds for
all sites and `Q` is positive definite, in which case the density is necessarily that of
`N(μ, (I - C)⁻¹ M)` (`TauCeti.gaussianDensity`).

This file formalizes Gaussian conditional specifications (`TauCeti.gaussianDensity` and
`TauCeti.HasGaussianFullConditionals`), proves that `N(μ, (I - C)⁻¹ M)` satisfies the prescribed
full conditionals when `Q` is positive definite, proves Besag's converse that any probability
density with those full conditionals satisfies the symmetry and positive-definiteness conditions
and equals `gaussianDensity μ ((I - C)⁻¹ M)`, and gives an eigenvalue criterion for positive
definiteness under symmetry.

## Main definitions

* `TauCeti.gaussianDensity`: the density of `N(μ, V)` on `S → ℝ`, read in coordinates from
  `TauCeti.Probability.multivariateGaussianPDFReal`.
* `TauCeti.HasGaussianFullConditionals`: the predicate that every single-site full conditional of
  a density against Lebesgue measure is Gaussian with prescribed mean coefficients `C` and
  variances `κ`.

## Main results

* `TauCeti.hasGaussianFullConditionals_gaussianDensity`: if `Q = diag(κ)⁻¹ (I - C)` is positive
  definite, then `gaussianDensity μ ((I - C)⁻¹ diag(κ))` has the prescribed Gaussian full
  conditionals and defines the coordinate pushforward of `multivariateGaussian`.
* `TauCeti.eq_gaussianDensity_of_hasGaussianFullConditionals`: a probability density with these
  Gaussian full conditionals satisfies `C i j κ j = C j i κ i`, has positive definite
  `Q = diag(κ)⁻¹ (I - C)`, and equals `gaussianDensity μ ((I - C)⁻¹ diag(κ))`.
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

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

variable {S : Type*}

namespace TauCeti

variable [Fintype S] [DecidableEq S]

/-! ### Auxiliary matrix lemmas for `diag(κ)⁻¹ (I - C)` -/

private theorem isHermitian_inv_diagonal_mul_one_sub {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, κ i ≠ 0) (hsymm : ∀ i j, C i j * κ j = C j i * κ i) :
    ((diagonal κ)⁻¹ * (1 - C)).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  rw [inv_diagonal_of_ne_zero hκ, diagonal_mul, diagonal_mul, star_trivial]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_ne hij, one_apply_ne hij.symm,
      Pi.inv_apply, Pi.inv_apply]
    field_simp [hκ i, hκ j]
    linarith [hsymm i j]

private theorem inv_inv_diagonal_mul_one_sub {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, κ i ≠ 0) :
    ((diagonal κ)⁻¹ * (1 - C))⁻¹ = (1 - C)⁻¹ * diagonal κ := by
  rw [Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_det_diagonal_iff.2 fun i ↦ (hκ i).isUnit)]

private theorem inv_diagonal_mul_one_sub_apply_self {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, κ i ≠ 0) (hC : ∀ i, C i i = 0) (i : S) :
    ((diagonal κ)⁻¹ * (1 - C)) i i = (κ i)⁻¹ := by
  rw [inv_diagonal_of_ne_zero hκ, diagonal_mul, Matrix.sub_apply, one_apply_eq, hC i, sub_zero,
    mul_one, Pi.inv_apply]

private theorem inv_diagonal_mul_one_sub_apply_of_ne {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, κ i ≠ 0) {i j : S} (hij : i ≠ j) :
    ((diagonal κ)⁻¹ * (1 - C)) i j = -C i j / κ i := by
  rw [inv_diagonal_of_ne_zero hκ, diagonal_mul, Matrix.sub_apply, one_apply_ne hij, zero_sub,
    Pi.inv_apply, div_eq_inv_mul]

private theorem sum_inv_diagonal_mul_one_sub_mul {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, κ i ≠ 0) (i : S) (v : S → ℝ) :
    ∑ j ∈ Finset.univ.erase i, ((diagonal κ)⁻¹ * (1 - C)) i j * v j =
      -(κ i)⁻¹ * ∑ j ∈ Finset.univ.erase i, C i j * v j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inv_diagonal_mul_one_sub_apply_of_ne hκ (Finset.ne_of_mem_erase hj).symm]
  ring

private theorem ne_zero_of_posDef_inv_diagonal_mul {C : Matrix S S ℝ} {κ : S → ℝ≥0}
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) (i : S) : κ i ≠ 0 := by
  intro h0
  have : Nonempty S := ⟨i⟩
  have hdet : (diagonal fun j ↦ (κ j : ℝ)).det = 0 := by
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  have hinv : (diagonal fun j ↦ (κ j : ℝ))⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  have hpos := hQ.det_pos
  rw [hinv, zero_mul, Matrix.det_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Coordinate multivariate Gaussian density -/

/-- The density of `N(μ, V)` on `S → ℝ`, obtained from
`TauCeti.Probability.multivariateGaussianPDFReal` in coordinates. -/
def gaussianDensity (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) : ℝ≥0 :=
  (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V
    (WithLp.toLp 2 x)).toNNReal

/-- Unfolding formula for `TauCeti.gaussianDensity`. -/
theorem gaussianDensity_def (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) :
    gaussianDensity μ V x =
      (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V
        (WithLp.toLp 2 x)).toNNReal :=
  (rfl)

/-- Coercion of `TauCeti.gaussianDensity` to `ℝ` recovers
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
@[simp]
theorem coe_gaussianDensity (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) :
    (gaussianDensity μ V x : ℝ) =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V (WithLp.toLp 2 x) :=
  Real.coe_toNNReal _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)

/-- Coercion of `TauCeti.gaussianDensity` to `ℝ≥0∞` recovers
`TauCeti.Probability.multivariateGaussianPDF`. -/
@[simp]
theorem coe_gaussianDensity_ennreal (μ : S → ℝ) (V : Matrix S S ℝ) (x : S → ℝ) :
    (gaussianDensity μ V x : ℝ≥0∞) =
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 μ) V (WithLp.toLp 2 x) := by
  rw [gaussianDensity_def, ENNReal.ofNNReal_toNNReal,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- `TauCeti.gaussianDensity` is strictly positive whenever `V.det > 0`. -/
theorem gaussianDensity_pos {V : Matrix S S ℝ} (hdet : 0 < V.det) (μ x : S → ℝ) :
    0 < gaussianDensity μ V x :=
  Real.toNNReal_pos.mpr (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet _ _)

/-- `TauCeti.gaussianDensity` is measurable in the configuration. -/
@[fun_prop]
theorem measurable_gaussianDensity (μ : S → ℝ) (V : Matrix S S ℝ) :
    Measurable (gaussianDensity μ V) := by
  have hdef : gaussianDensity μ V = fun x ↦
      (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) V
        (WithLp.toLp 2 x)).toNNReal :=
    funext (gaussianDensity_def μ V)
  rw [hdef]
  exact ((TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).comp
    (MeasurableEquiv.toLp 2 (S → ℝ)).measurable).real_toNNReal

/-- For positive definite `V`, Lebesgue measure weighted by `TauCeti.gaussianDensity μ V` is the
coordinate pushforward of `multivariateGaussian (WithLp.toLp 2 μ) V`. -/
theorem withDensity_gaussianDensity {V : Matrix S S ℝ} (hV : V.PosDef) (μ : S → ℝ) :
    (volume : Measure (S → ℝ)).withDensity (fun x ↦ (gaussianDensity μ V x : ℝ≥0∞)) =
      (multivariateGaussian (WithLp.toLp 2 μ) V).map WithLp.ofLp := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV,
    ← MeasurableEquiv.coe_toLp_symm 2 (S → ℝ),
    MeasurableEquiv.map_withDensity,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp S).map_eq]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  exact coe_gaussianDensity_ennreal μ V x

/-- For positive definite `V`, `TauCeti.gaussianDensity μ V` has unit Lebesgue integral. -/
theorem lintegral_gaussianDensity_eq_one {V : Matrix S S ℝ} (hV : V.PosDef) (μ : S → ℝ) :
    ∫⁻ x, (gaussianDensity μ V x : ℝ≥0∞) = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_gaussianDensity hV μ,
    ← MeasurableEquiv.coe_toLp_symm 2 (S → ℝ),
    Measure.map_apply (MeasurableEquiv.toLp 2 (S → ℝ)).symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-! ### Gaussian full conditionals -/

/-- A density `π : (S → ℝ) → ℝ≥0` has **Gaussian full conditionals** with mean `μ`, regression
coefficients `C`, and conditional variances `κ` if at every site `i` and configuration `x`, the
pointwise full conditional against Lebesgue measure is
`N(μ i + ∑_{j ≠ i} C i j (x j - μ j), κ i)`. -/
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

/-- **Symmetry of Gaussian conditional specifications.** Comparing the two two-site paths from `μ`
forces `C i j * κ j = C j i * κ i`. -/
theorem HasGaussianFullConditionals.mul_eq_mul {π : (S → ℝ) → ℝ≥0} {μ : S → ℝ}
    {C : Matrix S S ℝ} {κ : S → ℝ≥0} (h : HasGaussianFullConditionals π μ C κ)
    {i j : S} (hκi : κ i ≠ 0) (hκj : κ j ≠ 0) :
    C i j * (κ j : ℝ) = C j i * (κ i : ℝ) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hp₁ := h.log_update_update_sub_log hκi hκj hij
  have hp₂ := h.log_update_update_sub_log hκj hκi hij.symm
  rw [Function.update_comm hij.symm (μ j + 1) (μ i + 1) μ] at hp₂
  have hκi' : (κ i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hκi
  have hκj' : (κ j : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hκj
  have heq := hp₁.symm.trans hp₂
  field_simp [hκi', hκj'] at heq
  linarith

/-- **Quadratic form of a density with Gaussian full conditionals.** Walking from `μ` to `x` one
coordinate at a time determines `π` up to the constant `π μ`. -/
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
    (isHermitian_inv_diagonal_mul_one_sub hκr fun i j ↦ h.mul_eq_mul (hκ i) (hκ j)).isSymm
  suffices hlog : ∀ A : Finset S,
      Real.log (π (A.piecewise x μ)) - Real.log (π μ) =
        -((A.piecewise x μ - μ) ⬝ᵥ Q *ᵥ (A.piecewise x μ - μ)) / 2 by
    have huniv := hlog Finset.univ
    simp only [Finset.piecewise_univ] at huniv
    have hπx := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (h.apply_ne_zero (hκ i₀) x))
    have hπμ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (h.apply_ne_zero (hκ i₀) μ))
    rw [← Real.exp_log hπx, ← Real.exp_log hπμ, ← Real.exp_add]
    congr 1
    linarith
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.piecewise_insert]
    set w : S → ℝ := A.piecewise x μ
    have hwi : w i = μ i := by simp [w, hi]
    have hstep := h.log_update_sub_log_update (hκ i) w (x i) (μ i)
    rw [← hwi, Function.update_eq_self] at hstep
    have hq1 := hQsymm.update_sub_dotProduct_mulVec μ w i (x i)
    have hq2 := hQsymm.update_sub_dotProduct_mulVec μ w i (μ i)
    rw [← hwi, Function.update_eq_self, sub_self] at hq2
    have hsum : ∑ j ∈ Finset.univ.erase i, Q i j * (w j - μ j) =
        -(κ i : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, C i j * (w j - μ j) :=
      sum_inv_diagonal_mul_one_sub_mul hκr i (fun j ↦ w j - μ j)
    have hdiag : Q i i = (κ i : ℝ)⁻¹ := inv_diagonal_mul_one_sub_apply_self hκr hC i
    have hdiff : -((Function.update w i (x i) - μ) ⬝ᵥ Q *ᵥ (Function.update w i (x i) - μ)) / 2 -
        -((w - μ) ⬝ᵥ Q *ᵥ (w - μ)) / 2 =
        ((μ i - (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (w j - μ j))) ^ 2 -
          (x i - (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (w j - μ j))) ^ 2) /
          (2 * (κ i : ℝ)) := by
      rw [hq1, hq2, hsum, hdiag]
      have hκi := hκr i
      field_simp [hκi]
      ring
    rw [hwi] at hstep
    linarith

/-! ### Conditional autoregression and Besag's converse -/

private theorem gaussianDensity_update_eq_mul_gaussianPDF (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) (i : S) (x : S → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ,
      (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))
          (Function.update x i y) : ℝ≥0∞) =
        ENNReal.ofReal c *
          gaussianPDF (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j)) (κ i) y := by
  have hκ : ∀ j, κ j ≠ 0 := ne_zero_of_posDef_inv_diagonal_mul hQ
  have hκr : ∀ j, (κ j : ℝ) ≠ 0 := fun j ↦ NNReal.coe_ne_zero.mpr (hκ j)
  set Q : Matrix S S ℝ := (diagonal fun j ↦ (κ j : ℝ))⁻¹ * (1 - C)
  set V : Matrix S S ℝ := (1 - C)⁻¹ * diagonal fun j ↦ (κ j : ℝ)
  have hVeq : V = Q⁻¹ := (inv_inv_diagonal_mul_one_sub hκr).symm
  have hVinv : V⁻¹ = Q := by rw [hVeq, nonsing_inv_nonsing_inv Q hQ.det_pos.ne'.isUnit]
  have hVdet : 0 < V.det := (hVeq ▸ hQ.inv).det_pos
  set a : S → ℝ := Function.update (x - μ) i 0
  set s : ℝ := ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j)
  set pref : ℝ := (2 * Real.pi) ^ (-(Fintype.card S : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2)
  set c : ℝ := pref * Real.sqrt (2 * Real.pi * (κ i : ℝ)) *
    Real.exp (-(a ⬝ᵥ Q *ᵥ a - s ^ 2 / (κ i : ℝ)) / 2)
  have hc : 0 < c := by
    have : 0 < (κ i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hκ i))
    positivity
  refine ⟨c, hc, fun y ↦ ?_⟩
  rw [coe_gaussianDensity_ennreal, TauCeti.Probability.multivariateGaussianPDF_def,
    gaussianPDF_def, ← ENNReal.ofReal_mul hc.le]
  refine congrArg ENNReal.ofReal ?_
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, gaussianPDFReal_def, hVinv]
  dsimp only
  have hdiag : Q i i = (κ i : ℝ)⁻¹ := inv_diagonal_mul_one_sub_apply_self hκr hC i
  rw [← WithLp.toLp_sub, real_inner_comm, Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec,
    hQ.isHermitian.isSymm.update_sub_dotProduct_mulVec μ x i y, hdiag]
  have hsum : ∑ j ∈ Finset.univ.erase i, Q i j * (x j - μ j) = -(κ i : ℝ)⁻¹ * s :=
    sum_inv_diagonal_mul_one_sub_mul hκr i (fun j ↦ x j - μ j)
  rw [hsum]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (κ i : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by
      have : 0 < (κ i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hκ i))
      positivity)).ne'
  have hexp :
      -(a ⬝ᵥ Q *ᵥ a + 2 * (y - μ i) * (-(κ i : ℝ)⁻¹ * s) + (κ i : ℝ)⁻¹ * (y - μ i) ^ 2) / 2 =
        -(a ⬝ᵥ Q *ᵥ a - s ^ 2 / (κ i : ℝ)) / 2 + -(y - (μ i + s)) ^ 2 / (2 * (κ i : ℝ)) := by
    field_simp [hκr i]
    ring
  rw [hexp, Real.exp_add]
  dsimp only [c, pref]
  field_simp [hsqrt_ne]

/-- **Conditional autoregression.** If `Q = diag(κ)⁻¹ (I - C)` is positive definite and `C` has
zero diagonal, then `gaussianDensity μ ((I - C)⁻¹ diag(κ))` has the Gaussian full conditionals
`x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`, and Lebesgue measure with this
density is the coordinate pushforward of `multivariateGaussian`. -/
theorem hasGaussianFullConditionals_gaussianDensity (μ : S → ℝ) {C : Matrix S S ℝ}
    {κ : S → ℝ≥0} (hC : ∀ i, C i i = 0)
    (hQ : ((diagonal fun i ↦ (κ i : ℝ))⁻¹ * (1 - C)).PosDef) :
    HasGaussianFullConditionals
        (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))) μ C κ ∧
      (volume : Measure (S → ℝ)).withDensity
          (fun x ↦ (gaussianDensity μ ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ)) x : ℝ≥0∞)) =
        (multivariateGaussian (WithLp.toLp 2 μ)
          ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))).map WithLp.ofLp := by
  have hκ : ∀ i, κ i ≠ 0 := ne_zero_of_posDef_inv_diagonal_mul hQ
  have hκr : ∀ i, (κ i : ℝ) ≠ 0 := fun i ↦ NNReal.coe_ne_zero.mpr (hκ i)
  have hV : ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ)).PosDef := by
    rw [← inv_inv_diagonal_mul_one_sub hκr]
    exact hQ.inv
  refine ⟨fun i x ↦ ?_, withDensity_gaussianDensity hV μ⟩
  obtain ⟨c, hc, hfac⟩ := gaussianDensity_update_eq_mul_gaussianPDF μ hC hQ i x
  funext y
  rw [fullConditional_def, siteNormalizer_def]
  simp_rw [hfac]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianPDF_eq_one _ (hκ i),
    mul_one, mul_comm]
  simpa only [one_mul, div_one] using
    ENNReal.mul_div_mul_right (gaussianPDF (μ i + ∑ j ∈ Finset.univ.erase i, C i j * (x j - μ j))
      (κ i) y) 1 (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top

/-- **Besag's Gaussian conditional specification theorem (converse).** A probability density on
`S → ℝ` with Gaussian full conditionals `x_i ∣ x_{-i} ~ N(μ_i + ∑_{j ≠ i} C i j (x_j - μ_j), κ i)`
satisfies the symmetry condition `C i j κ j = C j i κ i`, has positive definite precision matrix
`diag(κ)⁻¹ (I - C)`, and equals `gaussianDensity μ ((I - C)⁻¹ diag(κ))` everywhere. -/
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
  have hQherm : Q.IsHermitian := isHermitian_inv_diagonal_mul_one_sub hκr hsymm
  have hexp (x : S → ℝ) : (π x : ℝ) = (π μ : ℝ) * Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2) :=
    h.eq_mul_exp hκ' hC x
  have hmass' :
      ∫⁻ x, ENNReal.ofReal ((π μ : ℝ) * Real.exp (-((x - μ) ⬝ᵥ Q *ᵥ (x - μ)) / 2)) = 1 := by
    rw [← hmass]
    exact lintegral_congr fun x ↦ by rw [← hexp x, ENNReal.ofReal_coe_nnreal]
  obtain ⟨hQ, hc⟩ :=
    (hQherm.lintegral_ofReal_mul_exp_neg_dotProduct_mulVec_div_two_eq_one_iff μ (π μ)).1 hmass'
  have hVeq : (1 - C)⁻¹ * diagonal (fun i ↦ (κ i : ℝ)) = Q⁻¹ :=
    (inv_inv_diagonal_mul_one_sub hκr).symm
  have hVinv : ((1 - C)⁻¹ * diagonal fun i ↦ (κ i : ℝ))⁻¹ = Q := by
    rw [hVeq, nonsing_inv_nonsing_inv Q hQ.det_pos.ne'.isUnit]
  refine ⟨hsymm, hQ, funext fun x ↦ NNReal.coe_injective ?_⟩
  rw [hexp x, hc, coe_gaussianDensity, TauCeti.Probability.multivariateGaussianPDFReal_def,
    ← hVeq, hVinv]
  dsimp only
  rw [← WithLp.toLp_sub, real_inner_comm,
    Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec]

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
    isHermitian_inv_diagonal_mul_one_sub (fun i ↦ (hκ i).ne') hsymm
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin]
  exact posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos hκ hH

end TauCeti
