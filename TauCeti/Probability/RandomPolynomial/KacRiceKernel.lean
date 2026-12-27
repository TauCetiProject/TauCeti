/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.RandomPolynomial.FubiniStudy
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Wishart.AbsDet
import TauCeti.Probability.Independence.Pi

/-!
# The Kac–Rice kernel of a Gaussian system of random linear combinations

Let `A 0, …, A (m - 1)` be independent centred Gaussian vectors, `A i` with covariance `S i`, let
`φ i k` be real functions on `ℝᵐ`, and consider the random map `X t = (∑ k, A i k * φ i k t)ᵢ` from
`ℝᵐ` to itself. The covariances, the functions and the numbers of coefficients may differ from row
to row. The Kac–Rice formula expresses the mean number of solutions of `X t = u` through the density
of `X t` at `u` times the conditional mean of `|det DX(t)|` given `X t = u`. This file computes that
product, `TauCeti.kacRiceKernel S φ t u`, and shows that for identically distributed rows
(`S i = S` and `φ i = φ`) it is the Edelman–Kostlan intensity `Matrix.commonZeroIntensity S φ t` at
the level `u = 0`.

Write `vᵢ = (φ i k t)ₖ`, `wᵢⱼ = (∂ⱼ φ i k (t))ₖ`, `qᵢ(x, y) = x ⬝ᵥ S i *ᵥ y` and `qᵢ = qᵢ(vᵢ, vᵢ)`,
and suppose that `qᵢ > 0` for every `i` and that the `φ i k` are differentiable at `t`. The value
`X t` has law `N(0, diag(qᵢ))`. Linear regression of each row of the derivative matrix on the value
of the same row gives `∂ⱼ Xᵢ(t) = Zᵢⱼ + Xᵢ(t) qᵢ(vᵢ, wᵢⱼ) / qᵢ`, where the rows of `Z` are
independent of each other and of `X t`, row `i` has law `N(0, qᵢ Gᵢ)`, and `Gᵢ` is the pulled-back
Fubini–Study metric `Matrix.fubiniStudyPullback (S i) (φ i) t`. So the kernel at `u` is the density
of `N(0, diag(qᵢ))` at `u` times the mean of `|det (Zᵢⱼ + uᵢ qᵢ(vᵢ, wᵢⱼ) / qᵢ)|`. At `u = 0`, if
the `Gᵢ` are proportional to one matrix, as they are for identically distributed rows, the mean
absolute determinant of a square Gaussian matrix evaluates the kernel.

## Main definitions

* `TauCeti.kacRiceKernel`: the kernel.

## Main results

* `TauCeti.lintegral_mul_abs_det_fderiv_eq_lintegral_mul_kacRiceKernel`: for measurable `g ≥ 0`,
  `E[g(X t) |det DX(t)|] = ∫ g(u) kacRiceKernel S φ t u du`.
* `TauCeti.kacRiceKernel_zero_of_fubiniStudyPullback_eq_smul`: the kernel at `u = 0` for rows whose
  metrics `Gᵢ` are proportional to one matrix.
* `Matrix.PosSemidef.kacRiceKernel_zero`: for identically distributed rows, the kernel at `u = 0` is
  the intensity of common zeros.
* `TauCeti.kacRiceKernel_mul_zero`: multiplying the functions of each row by a function that does
  not vanish at `t` does not change the kernel at `t` and the level `0`.
* `TauCeti.det_fderiv_toLp_sum_mul`: the Jacobian determinant of the random map in terms of the
  derivatives of the functions `φ i k`.
* `TauCeti.kacRiceKernel_congr`: the kernel at `t` depends only on the functions near `t`.
* `TauCeti.continuous_kacRiceKernel`: the kernel is continuous in the level `u`.
* `TauCeti.measurable_uncurry_kacRiceKernel`: the kernel is jointly measurable in the point `t` and
  the level `u`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 7.1.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of Shub
  and Smale and some extensions*, Found. Comput. Math. 5 (2005), 125–144, for the regression
  argument.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

variable {m : ℕ}

namespace TauCeti

variable {ι : Fin m → Type*} [∀ i, Fintype (ι i)]

/-- The Kac–Rice kernel at the point `t` and the level `u` of the random map
`X t = (∑ k, A i k * φ i k t)ᵢ`, for independent rows `A i` of law `N(0, S i)`. With
`vᵢ = (φ i k t)ₖ`, `qᵢ(x, y) = x ⬝ᵥ S i *ᵥ y` and `qᵢ = qᵢ(vᵢ, vᵢ)`, it is the density expression of
`N(0, diag(qᵢ))` at `u` times the mean of `|det (zᵢⱼ + uᵢ qᵢ(vᵢ, ∂ⱼvᵢ) / qᵢ)|` for independent rows
`zᵢ` of law `N(0, qᵢ Gᵢ)`, where `Gᵢ` is `Matrix.fubiniStudyPullback (S i) (φ i) t`.

If every `S i` is positive semidefinite, every `φ i k` is differentiable at `t` and every `qᵢ` is
positive, this is the density of `X t` at `u` times the conditional mean of `|det DX(t)|` given
`X t = u`. If some `qᵢ` is `0`, then `X t` has no Lebesgue density, and the kernel is
`0` by convention. -/
def kacRiceKernel (S : ∀ i, Matrix (ι i) (ι i) ℝ) (φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ)
    (t u : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  multivariateGaussianPDF 0 (diagonal fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) u *
    ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m), ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i *
        (((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) /
          ((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)))).det|
      ∂Measure.pi fun i ↦ multivariateGaussian 0
        (((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) • (S i).fubiniStudyPullback (φ i) t)

/-- The defining formula of the Kac–Rice kernel. -/
theorem kacRiceKernel_def (S : ∀ i, Matrix (ι i) (ι i) ℝ)
    (φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ) (t u : EuclideanSpace ℝ (Fin m)) :
    kacRiceKernel S φ t u =
      multivariateGaussianPDF 0 (diagonal fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) u *
        ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m), ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i *
            (((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) /
              ((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)))).det|
          ∂Measure.pi fun i ↦ multivariateGaussian 0
            (((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) • (S i).fubiniStudyPullback (φ i) t) := (rfl)

/-- The Kac–Rice kernel is `0` where some value `∑ k, A i k * φ i k t` has variance `0`. -/
theorem kacRiceKernel_eq_zero {S : ∀ i, Matrix (ι i) (ι i) ℝ}
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (h : (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) = 0) (u : EuclideanSpace ℝ (Fin m)) :
    kacRiceKernel S φ t u = 0 := by
  have hdet : (diagonal fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)).det = 0 := by
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  rw [kacRiceKernel_def, multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  simp [hdet, zero_rpow (by norm_num : -(1 : ℝ) / 2 ≠ 0)]

/-- The Kac–Rice kernel at the point `t` depends only on the functions near `t`. -/
theorem kacRiceKernel_congr (S : ∀ i, Matrix (ι i) (ι i) ℝ)
    {φ ψ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i k, φ i k =ᶠ[nhds t] ψ i k) : kacRiceKernel S φ t = kacRiceKernel S ψ t := by
  ext u
  simp only [kacRiceKernel_def, fubiniStudyPullback_congr (S _) (h _), (h _ _).fderiv_eq,
    (h _ _).eq_of_nhds]

/-- The kernel at the level `0`: the density expression of `N(0, diag(qᵢ))` at `0` times the mean
absolute determinant of a matrix with independent rows of laws `N(0, qᵢ Gᵢ)`. -/
theorem kacRiceKernel_zero_eq (S : ∀ i, Matrix (ι i) (ι i) ℝ)
    (φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    kacRiceKernel S φ t 0 =
      multivariateGaussianPDF 0 (diagonal fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) 0 *
        ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m), ENNReal.ofReal |(Matrix.of fun i j ↦ z i j).det|
          ∂Measure.pi fun i ↦ multivariateGaussian 0
            (((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) • (S i).fubiniStudyPullback (φ i) t) := by
  simp [kacRiceKernel_def]

/-- Scaling the coordinates by `g i ≠ 0` divides the density expression of `N(0, diag(qᵢ))` at `0`
by `|∏ i, g i|`. -/
private theorem multivariateGaussianPDF_diagonal_sq_mul_zero {g : Fin m → ℝ} (hg : ∀ i, g i ≠ 0)
    (q : Fin m → ℝ) :
    multivariateGaussianPDF 0 (diagonal fun i ↦ g i ^ 2 * q i) 0 * ENNReal.ofReal |∏ i, g i| =
      multivariateGaussianPDF 0 (diagonal q) 0 := by
  set c : ℝ := ∏ i, g i with hcdef
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hg i
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  simp only [det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow, ← hcdef, sub_self, map_zero,
    inner_zero_left, neg_zero, zero_div, exp_zero, mul_one]
  congr 1
  rcases le_or_gt 0 (∏ i, q i) with hp | hp
  · have hroot : (c ^ 2) ^ (-(1 : ℝ) / 2) * |c| = 1 := by
      rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg c)]
      norm_num [rpow_neg_one, abs_ne_zero.2 hc]
    rw [mul_rpow (sq_nonneg _) hp]
    linear_combination
      ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * (∏ i, q i) ^ (-(1 : ℝ) / 2)) * hroot
  · -- the real power with exponent `-1/2` vanishes at a negative base
    have hcos : cos (-(1 : ℝ) / 2 * π) = 0 := by
      rw [show -(1 : ℝ) / 2 * π = -(π / 2) by ring, cos_neg, cos_pi_div_two]
    rw [rpow_def_of_neg (mul_neg_of_pos_of_neg (by positivity) hp), rpow_def_of_neg hp, hcos]
    simp

/-- **Projective invariance of the kernel at level zero.** Multiplying the functions of row `i` by a
function `g i` that does not vanish at `t` changes neither the zeros of the row near `t` nor the
kernel at `t` and the level `0`. -/
theorem kacRiceKernel_mul_zero {S : ∀ i, Matrix (ι i) (ι i) ℝ}
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hS : ∀ i, (S i).IsHermitian) {g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ∀ i, DifferentiableAt ℝ (g i) t) (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (hgt : ∀ i, g i t ≠ 0) :
    kacRiceKernel S (fun i k x ↦ g i x * φ i k x) t 0 = kacRiceKernel S φ t 0 := by
  have hq (i : Fin m) : (fun k ↦ g i t * φ i k t) ⬝ᵥ S i *ᵥ (fun k ↦ g i t * φ i k t) =
      g i t ^ 2 * ((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) := by
    have h : (fun k ↦ g i t * φ i k t) = g i t • (φ i · t) := by ext; simp
    rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, sq]
  set q : Fin m → ℝ := fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)
  set c : ℝ := ∏ i, g i t
  have hmap : (Measure.pi fun i ↦ multivariateGaussian 0
        ((g i t ^ 2 * q i) • (S i).fubiniStudyPullback (φ i) t)) =
      (Measure.pi fun i ↦ multivariateGaussian 0 (q i • (S i).fubiniStudyPullback (φ i) t)).map
        fun z i ↦ g i t • z i := by
    rw [Measure.pi_map_pi fun i ↦ by fun_prop]
    congr 1 with i : 1
    simpa [mul_smul] using
      (map_add_smul_multivariateGaussian 0 (q i • (S i).fubiniStudyPullback (φ i) t) 0 (g i t)).symm
  have hdet (z : Fin m → EuclideanSpace ℝ (Fin m)) :
      ENNReal.ofReal |(Matrix.of fun i j ↦ (g i t • z i) j).det| =
        ENNReal.ofReal |c| * ENNReal.ofReal |(Matrix.of fun i j ↦ z i j).det| := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← det_mul_column]
    simp
  have hdm : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal |(Matrix.of fun i j ↦ z i j).det| := by
    refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).abs.measurable.ennreal_ofReal
    simp only [of_apply]
    fun_prop
  have hpdf := multivariateGaussianPDF_diagonal_sq_mul_zero hgt q
  rw [kacRiceKernel_zero_eq, kacRiceKernel_zero_eq]
  simp only [hq, (hS _).fubiniStudyPullback_mul (hg _) (hφ _) (hgt _)]
  rw [hmap, lintegral_map hdm (by fun_prop)]
  simp only [hdet]
  rw [lintegral_const_mul _ hdm, ← mul_assoc, hpdf]

/-- The product of the density of `N(0, diag(qᵢ))` at `0` and the mean absolute determinant of a
matrix with independent rows of laws `N(0, qᵢ cᵢ G)`, written with `d = (∏ i, cᵢ) det G`. -/
private theorem multivariateGaussianPDFReal_diagonal_zero_mul {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (d : ℝ) :
    multivariateGaussianPDFReal 0 (diagonal q) 0 *
        (√(2 ^ m * ((∏ i, q i) * d)) * Gamma (((m : ℝ) + 1) / 2) / √π) =
      π ^ (-((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2) * √d := by
  have hhalf (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = (√x)⁻¹ := by
    rw [neg_div, rpow_neg hx, sqrt_eq_rpow]
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ (-(m : ℝ) / 2) = (√(x ^ m))⁻¹ := by
    rw [← hhalf _ (by positivity), ← rpow_natCast, ← rpow_mul hx]
    ring_nf
  have hpi : π ^ (-((m : ℝ) + 1) / 2) = (√(π ^ m))⁻¹ * (√π)⁻¹ := by
    rw [← hpow _ pi_pos.le, ← hhalf _ pi_pos.le, ← rpow_add pi_pos]
    ring_nf
  have hprod : 0 < ∏ i, q i := Finset.prod_pos fun i _ ↦ hq i
  rw [multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_self, map_zero, inner_zero_left, neg_zero, zero_div, exp_zero,
    mul_one, det_diagonal]
  rw [hpow _ (by positivity), hhalf _ hprod.le, hpi, mul_pow, sqrt_mul (by positivity),
    sqrt_mul (by positivity), sqrt_mul hprod.le]
  field_simp

/-- **The Kac–Rice kernel at level zero for rows with proportional metrics.** Suppose that the
covariances `S i` are positive semidefinite and that the pulled-back Fubini–Study metrics at `t` of
the rows are `c i • G`, with `c i ≥ 0`. Then the kernel at the level `0` is
`π^(-(m+1)/2) Γ((m+1)/2) ((∏ i, c i) det G)^(1/2)`. -/
theorem kacRiceKernel_zero_of_fubiniStudyPullback_eq_smul {S : ∀ i, Matrix (ι i) (ι i) ℝ}
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hS : ∀ i, (S i).PosSemidef) {G : Matrix (Fin m) (Fin m) ℝ} {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hG : ∀ i, (S i).fubiniStudyPullback (φ i) t = c i • G) :
    kacRiceKernel S φ t 0 = ENNReal.ofReal (π ^ (-((m : ℝ) + 1) / 2) *
      Gamma (((m : ℝ) + 1) / 2) * √((∏ i, c i) * G.det)) := by
  -- if some metric `c i • G` vanishes, so does the right side
  have hzero (i : Fin m) (h : c i • G = 0) : (∏ i, c i) * G.det = 0 := by
    have : Nonempty (Fin m) := ⟨i⟩
    rcases smul_eq_zero.1 h with h | h
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    · rw [h, det_zero, mul_zero]
  by_cases hq0 : ∃ i, (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) = 0
  · obtain ⟨i, hi⟩ := hq0
    rw [kacRiceKernel_eq_zero hi, hzero i (by rw [← hG, fubiniStudyPullback_eq_zero hi])]
    simp
  have hq (i : Fin m) : 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) :=
    (by simpa using (hS i).dotProduct_mulVec_nonneg (φ i · t) :
      0 ≤ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)).lt_of_ne' fun h ↦ hq0 ⟨i, h⟩
  -- `G` may be replaced by a positive semidefinite matrix, namely `0` if every `c i` is `0`
  obtain ⟨G', hG', hGG', hdet⟩ : ∃ G' : Matrix (Fin m) (Fin m) ℝ, G'.PosSemidef ∧
      (∀ i, c i • G = c i • G') ∧ (∏ i, c i) * G.det = (∏ i, c i) * G'.det := by
    by_cases h : ∃ i, 0 < c i
    · obtain ⟨i, hi⟩ := h
      exact ⟨G, (posSemidef_smul_iff_of_pos hi).1 (hG i ▸ (hS i).fubiniStudyPullback (φ i) t),
        fun _ ↦ rfl, rfl⟩
    · have h0 (i : Fin m) : c i = 0 := (hc i).antisymm' (not_lt.1 fun hi ↦ h ⟨i, hi⟩)
      refine ⟨0, .zero, fun i ↦ by simp [h0], ?_⟩
      rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i⟩⟩
      · rw [Subsingleton.elim G 0]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (h0 i), zero_mul, zero_mul]
  obtain ⟨q, hqdef⟩ : ∃ q : Fin m → ℝ, ∀ i, (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) = q i :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hqdef] at hq
  rw [kacRiceKernel_def]
  simp only [hG, hGG', hdet, smul_smul, hqdef]
  have hmean := lintegral_abs_det_gaussian_smul (P := Measure.pi fun i : Fin m ↦
    multivariateGaussian 0 ((q i * c i) • G')) (X := fun i z ↦ z i) hG'
    (fun i ↦ mul_nonneg (hq i).le (hc i))
    (fun i ↦ (measurePreserving_eval (fun i ↦ multivariateGaussian 0 ((q i * c i) • G')) i).hasLaw)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  simp only [PiLp.zero_apply, zero_mul, add_zero, hmean, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _), Finset.prod_mul_distrib,
    mul_assoc (∏ i, q i), multivariateGaussianPDFReal_diagonal_zero_mul hq]

/-- **The Kac–Rice kernel at level zero is the Edelman–Kostlan intensity.** For identically
distributed rows, with positive semidefinite covariance `S` and functions `φ k`, the kernel at the
level `0` is `π^(-(m+1)/2) Γ((m+1)/2) (det G)^(1/2)`, where `G` is the pulled-back Fubini–Study
metric.

If the `φ k` are differentiable at `t` and `q(v, v) > 0`, for `v = (φ k t)ₖ` and
`q(x, y) = x ⬝ᵥ S *ᵥ y`, the left side is the density of the values of the system at `0` times the
conditional mean of the absolute Jacobian determinant given that the values are `0`. If
`q(v, v) = 0` and `m > 0`, both sides are `0`. -/
theorem _root_.Matrix.PosSemidef.kacRiceKernel_zero {κ : Type*} [Fintype κ] {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (φ : κ → EuclideanSpace ℝ (Fin m) → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    kacRiceKernel (fun _ ↦ S) (fun _ ↦ φ) t 0 = ENNReal.ofReal (S.commonZeroIntensity φ t) := by
  rw [kacRiceKernel_zero_of_fubiniStudyPullback_eq_smul (c := fun _ ↦ 1) (fun _ ↦ hS)
    (fun _ ↦ zero_le_one) fun _ ↦ (one_smul ℝ (S.fubiniStudyPullback φ t)).symm,
    commonZeroIntensity_def]
  simp

/-- The absolute determinant of the matrix `zᵢⱼ + uᵢ rᵢⱼ` is jointly continuous in `r`, `u` and the
rows `z i`. -/
private theorem continuous_abs_det_add_mul :
    Continuous fun p : (Fin m → Fin m → ℝ) × EuclideanSpace ℝ (Fin m) ×
        (Fin m → EuclideanSpace ℝ (Fin m)) ↦
      |(Matrix.of fun i j ↦ p.2.2 i j + p.2.1 i * p.1 i j).det| := by
  refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).abs
  simp only [of_apply]
  fun_prop

/-- For independent Gaussian rows `z i`, the absolute determinant of `zᵢⱼ + uᵢ rᵢⱼ` has an
integrable majorant that is uniform in the vectors `u` of norm at most `C`. -/
private theorem exists_integrable_abs_det_add_mul_le (G : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → Fin m → ℝ) (C : ℝ) :
    ∃ b : (Fin m → EuclideanSpace ℝ (Fin m)) → ℝ,
      Integrable b (Measure.pi fun i ↦ multivariateGaussian 0 (G i)) ∧
        ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ ≤ C → ∀ z,
          |(Matrix.of fun i j ↦ z i j + u i * r i j).det| ≤ b z := by
  refine ⟨fun z ↦ ∏ i, ∑ j, (|z i j| + C * |r i j|), Integrable.fintype_prod
    (f := fun i (x : EuclideanSpace ℝ (Fin m)) ↦ ∑ j, (|x j| + C * |r i j|))
    fun _ ↦ integrable_finsetSum _ fun j _ ↦ ?_, fun u hu z ↦ ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp IsGaussian.integrable_id).abs.add
      (integrable_const _)
  · -- the `ℓ¹` form of Hadamard's inequality
    refine (abs_det_le_prod_sum_abs _).trans (Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
      fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    rw [of_apply]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    gcongr
    exact (PiLp.norm_apply_le u i).trans hu

/-- **Continuity of the Kac–Rice kernel in the level.** For fixed `S`, `φ` and `t`, the kernel is a
continuous function of `u`. -/
theorem continuous_kacRiceKernel (S : ∀ i, Matrix (ι i) (ι i) ℝ)
    (φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    Continuous (kacRiceKernel S φ t) := by
  set q : Fin m → ℝ := fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)
  set r : Fin m → Fin m → ℝ := fun i j ↦
    ((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) / q i
  set G : Fin m → Matrix (Fin m) (Fin m) ℝ := fun i ↦ q i • (S i).fubiniStudyPullback (φ i) t
  set μ := Measure.pi fun i ↦ multivariateGaussian 0 (G i)
  let d (u : EuclideanSpace ℝ (Fin m)) (z : Fin m → EuclideanSpace ℝ (Fin m)) : ℝ :=
    |(Matrix.of fun i j ↦ z i j + u i * r i j).det|
  have hd : Continuous (Function.uncurry d) :=
    continuous_abs_det_add_mul.comp (Continuous.prodMk_right r)
  have hdm (u : EuclideanSpace ℝ (Fin m)) : AEStronglyMeasurable (d u) μ :=
    (hd.comp (Continuous.prodMk_right u)).aestronglyMeasurable
  have hcont : Continuous fun u ↦ ∫ z, d u z ∂μ := continuous_iff_continuousAt.2 fun u₀ ↦ by
    obtain ⟨b, hb, hdb⟩ := exists_integrable_abs_det_add_mul_le G r (‖u₀‖ + 1)
    refine continuousAt_of_dominated (bound := b) (.of_forall hdm) ?_ hb (.of_forall fun z ↦
      (hd.comp (Continuous.prodMk_left z)).continuousAt)
    filter_upwards [continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖u₀‖)] with u hu
    exact .of_forall fun z ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hdb u hu z)
  have hker : kacRiceKernel S φ t = fun u ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (diagonal q) u * ∫ z, d u z ∂μ) := by
    ext u
    obtain ⟨b, hb, hdb⟩ := exists_integrable_abs_det_add_mul_le G r ‖u‖
    have hint : Integrable (d u) μ := hb.mono' (hdm u) (.of_forall fun z ↦
      (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hdb u le_rfl z))
    rw [ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
      kacRiceKernel_def, multivariateGaussianPDF_def]
  rw [hker]
  exact ENNReal.continuous_ofReal.comp ((continuous_multivariateGaussianPDFReal _ _).mul hcont)

/-- **Joint measurability of the Kac–Rice kernel.** If the functions `φ i k` are measurable, the
kernel is jointly measurable in the point `t` and the level `u`. -/
theorem measurable_uncurry_kacRiceKernel (S : ∀ i, Matrix (ι i) (ι i) ℝ)
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ∀ i k, Measurable (φ i k)) :
    Measurable (Function.uncurry (kacRiceKernel S φ)) := by
  let q (i : Fin m) (t : EuclideanSpace ℝ (Fin m)) : ℝ := (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)
  have hq (i : Fin m) : Measurable (q i) := by
    simp only [q, dotProduct, mulVec]
    fun_prop
  let r (t : EuclideanSpace ℝ (Fin m)) (i j : Fin m) : ℝ :=
    ((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) / q i t
  have hr : Measurable r := by
    refine .of_eval fun i ↦ .of_eval fun j ↦ Measurable.div ?_ (hq i)
    simp only [dotProduct, mulVec]
    fun_prop
  -- the laws of the residual matrices form a Markov kernel in the point
  let η : Kernel (EuclideanSpace ℝ (Fin m)) (Fin m → EuclideanSpace ℝ (Fin m)) :=
    { toFun t := (ProbabilityMeasure.pi fun i ↦
        (⟨multivariateGaussian 0 (q i t • (S i).fubiniStudyPullback (φ i) t), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))).toMeasure
      measurable' := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure _ fun i ↦
        (measurable_multivariateGaussian.comp (measurable_const.prodMk
          ((hq i).smul (measurable_fubiniStudyPullback (S i) (hφ i))))).subtype_mk }
  have hη (t : EuclideanSpace ℝ (Fin m)) : η t = Measure.pi fun i ↦
      multivariateGaussian 0 (q i t • (S i).fubiniStudyPullback (φ i) t) :=
    ProbabilityMeasure.toMeasure_pi _
  have : IsMarkovKernel η := ⟨fun t ↦ by rw [hη]; infer_instance⟩
  have hdiag : Measurable fun t ↦ diagonal fun i ↦ q i t :=
    Matrix.measurable_iff.2 fun i j ↦ by
      by_cases h : i = j
      · simpa [h] using hq j
      · simp [h]
  have hdet := (continuous_abs_det_add_mul (m := m)).measurable.ennreal_ofReal.comp
    (((hr.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) :
      Measurable fun p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        (Fin m → EuclideanSpace ℝ (Fin m)) ↦ (r p.1.1, p.1.2, p.2))
  have hint := hdet.lintegral_kernel_prod_right' (κ := η.comap Prod.fst measurable_fst)
  have hpdf := (measurable_uncurry_multivariateGaussianPDFReal (ι := Fin m)).ennreal_ofReal.comp
    ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin m)))).prodMk
      ((hdiag.comp measurable_fst).prodMk measurable_snd))
  convert hpdf.mul hint using 1
  ext ⟨t, u⟩
  simp [Function.uncurry, kacRiceKernel_def, hη, multivariateGaussianPDF_def, q, r]

variable [∀ i, DecidableEq (ι i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S : ∀ i, Matrix (ι i) (ι i) ℝ} {A : ∀ i, Ω → EuclideanSpace ℝ (ι i)}
  {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}

/-- The regression residuals of the gradient rows are independent, row `i` with law
`N(0, qᵢ Gᵢ)`. -/
private theorem hasLaw_residuals (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hq : ∀ i, (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) ≠ 0) :
    HasLaw (fun ω i ↦ ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin (A i ω))
      (Measure.pi fun i ↦ multivariateGaussian 0
        (((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) • (S i).fubiniStudyPullback (φ i) t)) P := by
  refine (hind.comp (fun i ↦ ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin)
    fun _ ↦ by fun_prop).hasLaw_pi fun i ↦ ?_
  simpa [Function.comp_def, (hS i).isHermitian.transpose_mul_mul_gradientResidualMatrix (hq i)]
    using (hA i).affine_multivariateGaussian (hS i) ((S i).gradientResidualMatrix (φ i) t)ᵀ 0

/-- The values are independent of the regression residuals of the gradient rows. -/
private theorem indepFun_values_residuals (hS : ∀ i, (S i).PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P) (hind : iIndepFun A P)
    (hq : ∀ i, (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t) ≠ 0) :
    IndepFun (fun ω ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ i k t : EuclideanSpace ℝ (Fin m)))
      (fun ω i ↦ ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin (A i ω)) P := by
  let L (i : Fin m) : Matrix Unit (ι i) ℝ := replicateRow Unit (φ i · t)
  have hzero (i : Fin m) : L i * S i * ((S i).gradientResidualMatrix (φ i) t)ᵀᵀ = 0 := by
    ext _ j
    have h := dotProduct_mulVec_col_gradientResidualMatrix_eq_zero (hq i) j
    rw [transpose_transpose, Matrix.mul_assoc]
    simpa [L, Matrix.mul_apply, dotProduct, mulVec, col] using h
  have hLm (i : Fin m) : Measurable
      ((L i).toEuclideanLin : EuclideanSpace ℝ (ι i) → EuclideanSpace ℝ Unit) := by fun_prop
  have hRm (i : Fin m) : Measurable (((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin :
      EuclideanSpace ℝ (ι i) → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have h := iIndepFun.indepFun_pi_of_indepFun (P := P)
    (X := fun i ω ↦ (L i).toEuclideanLin (A i ω))
    (Y := fun i ω ↦ ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin (A i ω))
    (fun i ↦ (hLm i).comp_aemeasurable (hA i).aemeasurable)
    (fun i ↦ (hRm i).comp_aemeasurable (hA i).aemeasurable)
    (hind.comp (fun i x ↦ ((L i).toEuclideanLin x,
      ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin x)) fun i ↦ (hLm i).prodMk (hRm i))
    fun i ↦ (indepFun_matrix_of_hasLaw_multivariateGaussian_iff (hS i) (hA i) _ _).2 (hzero i)
  have h' := h.comp (φ := fun x ↦ (WithLp.toLp 2 fun i ↦ x i () : EuclideanSpace ℝ (Fin m)))
    (ψ := id) (by fun_prop) measurable_id
  simpa [Function.comp_def, L, mulVec, dotProduct, mul_comm] using h'

omit [∀ i, DecidableEq (ι i)] in
/-- The Jacobian determinant of the map `s ↦ (∑ k, a i k * φ i k s)ᵢ` at a point `t` where the
functions `φ i k` are differentiable: the determinant of the matrix `(∑ k, a i k * ∂ⱼ φ i k (t))ᵢⱼ`.
-/
theorem det_fderiv_toLp_sum_mul (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (a : ∀ i, EuclideanSpace ℝ (ι i)) :
    (fderiv ℝ (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ i k s : EuclideanSpace ℝ (Fin m)))
        t).det =
      (Matrix.of fun i j ↦
        ∑ k, a i k * fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)).det := by
  have hd (i : Fin m) : HasFDerivAt (fun s ↦ ∑ k, a i k * φ i k s)
      (∑ k, a i k • fderiv ℝ (φ i k) t) t :=
    HasFDerivAt.fun_sum fun k _ ↦ (hφ i k).hasFDerivAt.const_mul (a i k)
  have hdiff : DifferentiableAt ℝ
      (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ i k s : EuclideanSpace ℝ (Fin m))) t :=
    differentiableAt_euclidean.2 fun i ↦ (hd i).differentiableAt
  rw [← det_derivMatrix]
  congr 1
  ext i j
  rw [of_apply, of_apply, derivMatrix_apply, ← hdiff.fderiv_piLp_apply, (hd i).fderiv]
  simp

/-- **Regression of the derivative on the values.** The Jacobian determinant of the random map
`X t = (∑ k, a i k * φ i k t)ᵢ` in terms of the regression residuals of its gradient rows and of the
values. -/
private theorem det_fderiv_eq_det_residuals (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (S : ∀ i, Matrix (ι i) (ι i) ℝ) (a : ∀ i, EuclideanSpace ℝ (ι i)) :
    (fderiv ℝ (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ i k s : EuclideanSpace ℝ (Fin m)))
        t).det =
      (Matrix.of fun i j ↦ ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin (a i) j +
        (∑ k, a i k * φ i k t) *
          (((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) /
            ((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)))).det := by
  rw [det_fderiv_toLp_sum_mul hφ]
  congr 1
  ext i j
  rw [of_apply, of_apply]
  set c := ((φ i · t) ⬝ᵥ S i *ᵥ (fun k ↦ fderiv ℝ (φ i k) t (EuclideanSpace.single j 1))) /
    ((φ i · t) ⬝ᵥ S i *ᵥ (φ i · t)) with hc
  have hR : ((S i).gradientResidualMatrix (φ i) t)ᵀ.toEuclideanLin (a i) j =
      ∑ k, (fderiv ℝ (φ i k) t (EuclideanSpace.single j 1) - c * φ i k t) * a i k := by
    simp [mulVec, dotProduct, gradientResidualMatrix_apply, hc]
  rw [hR, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The integrand of `TauCeti.lintegral_prod_mul_abs_det_add_mul` is measurable. -/
private theorem measurable_mul_abs_det_add_mul (r : Fin m → Fin m → ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (Fin m)) ↦
      g p.1 * ENNReal.ofReal |(Matrix.of fun i j ↦ p.2 i j + p.1 i * r i j).det| :=
  (hg.comp measurable_fst).mul
    (continuous_abs_det_add_mul.comp (Continuous.prodMk_right r)).measurable.ennreal_ofReal

/-- Tonelli's theorem and the Gaussian density for an independent pair of a vector `u` of law
`N(0, diag(qᵢ))` and a matrix `z` with independent rows of laws `N(0, G i)`. -/
private theorem lintegral_prod_mul_abs_det_add_mul {q : Fin m → ℝ} (hq : ∀ i, 0 < q i)
    (G : Fin m → Matrix (Fin m) (Fin m) ℝ) (r : Fin m → Fin m → ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (Fin m)),
        g p.1 * ENNReal.ofReal |(Matrix.of fun i j ↦ p.2 i j + p.1 i * r i j).det|
        ∂(multivariateGaussian 0 (diagonal q)).prod
          (Measure.pi fun i ↦ multivariateGaussian 0 (G i)) =
      ∫⁻ u, g u * (multivariateGaussianPDF 0 (diagonal q) u *
        ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i * r i j).det|
          ∂Measure.pi fun i ↦ multivariateGaussian 0 (G i)) := by
  have hm := measurable_mul_abs_det_add_mul r hg
  rw [lintegral_prod _ hm.aemeasurable, multivariateGaussian_eq_withDensity (PosDef.diagonal hq),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _)
      hm.lintegral_prod_right']
  refine lintegral_congr fun u ↦ ?_
  have hu : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i * r i j).det| :=
    (continuous_abs_det_add_mul.comp ((Continuous.prodMk_right r).comp
      (Continuous.prodMk_right u))).measurable.ennreal_ofReal
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ hu, mul_left_comm]

/-- **The Kac–Rice kernel of a Gaussian system.** Let `A 0, …, A (m - 1)` be independent centred
Gaussian vectors, `A i` with covariance `S i`, let the functions `φ i k` be differentiable at `t`,
and let every value of the random map `X s = (∑ k, A i k * φ i k s)ᵢ` have positive variance at `t`.
Then for every measurable `g ≥ 0`,
`E[g(X t) |det DX(t)|] = ∫ g(u) kacRiceKernel S φ t u du`. -/
theorem lintegral_mul_abs_det_fderiv_eq_lintegral_mul_kacRiceKernel
    (hS : ∀ i, (S i).PosSemidef) (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 (S i)) P)
    (hind : iIndepFun A P) (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t)
    (hq : ∀ i, 0 < (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t))
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ i k t) * ENNReal.ofReal |(fderiv ℝ
        (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ i k s : EuclideanSpace ℝ (Fin m)))
          t).det| ∂P =
      ∫⁻ u, g u * kacRiceKernel S φ t u := by
  have := hind.isProbabilityMeasure
  have hvalues : HasLaw
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ i k t : EuclideanSpace ℝ (Fin m)))
      (multivariateGaussian 0 (diagonal fun i ↦ (φ i · t) ⬝ᵥ S i *ᵥ (φ i · t))) P := by
    have h := hind.hasLaw_inner_multivariateGaussian hA hS fun i ↦ WithLp.toLp 2 (φ i · t)
    have h0 : (WithLp.toLp 2 fun i ↦ ⟪WithLp.toLp 2 (φ i · t), 0⟫ :
        EuclideanSpace ℝ (Fin m)) = 0 := by
      ext
      simp
    rw [h0] at h
    simpa [PiLp.inner_apply] using h
  have hlaw := (indepFun_values_residuals hS hA hind fun i ↦ (hq i).ne').hasLaw_prod
    hvalues (hasLaw_residuals hS hA hind fun i ↦ (hq i).ne')
  simp_rw [det_fderiv_eq_det_residuals hφ S, kacRiceKernel_def]
  rw [← lintegral_prod_mul_abs_det_add_mul hq _ _ hg]
  exact hlaw.lintegral_comp (measurable_mul_abs_det_add_mul _ hg).aemeasurable

end TauCeti
