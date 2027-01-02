/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Data.Finsupp.Weight
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Fourth mixed moments of Gaussian laws

The fourth centered moment of four linear observables is the sum of the three products of
their pairwise covariances. The formula allows repeated observables and singular covariance.
For a multivariate Gaussian this gives the coordinate identity
`E[Zᵢ Zⱼ Zₖ Zₗ] = Sᵢⱼ Sₖₗ + Sᵢₖ Sⱼₗ + Sᵢₗ Sⱼₖ` for centered coordinates, together with the
centered second coordinate moment `E[Zᵢ Zⱼ] = Sᵢⱼ` and the coordinate-product covariance
`cov(Zᵢ Zⱼ, Zₖ Zₗ) = Sᵢₖ Sⱼₗ + Sᵢₗ Sⱼₖ`.

The linear-observable result is proved for Gaussian measures on real Banach spaces, then
specialized to the multivariate law and to standard Gaussian inner-product observables (mean
zero, `√(2 / π) ‖x‖` mean absolute value, `‖x‖²` second moment, `3 ‖x‖⁴` fourth moment, and
finite `Lᵖ` membership). Products of two continuous linear functionals lie in every finite `Lᵖ`
(`ProbabilityTheory.IsGaussian.memLp_mul_dual`), finite products of affine linear observables are
integrable, and so are polynomials in linear observables. Polarizing the existing scalar
fourth-moment formula avoids any invertibility requirement.

For a jointly Gaussian pair of real random variables it gives
`E[(X - E X)² (Y - E Y)²] = Var X Var Y + 2 cov(X, Y)²`, so the centred squares have covariance
`2 cov(X, Y)²`; for a real Gaussian process, the variance of a finite sum of centred squares is
`2 ∑_{i, j} cov(X i, X j)²`. These compute the variance of quadratic statistics such as the
quadratic variation of a Gaussian process, whose square integrability comes from that of the
square of a real Gaussian random variable (`ProbabilityTheory.HasGaussianLaw.memLp_sq`).

## References

* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika 12 (1918), 134–139.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Nat

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The product of two continuous linear functionals lies in `Lᵖ` for every finite `p` under any
Gaussian measure. -/
theorem memLp_mul_dual (μ : Measure E) [IsGaussian μ] (L₁ L₂ : StrongDual ℝ E)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun x ↦ L₁ x * L₂ x) p μ := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  exact (IsGaussian.memLp_dual μ L₁ (2 * p) h2p).fun_mul
    (IsGaussian.memLp_dual μ L₂ (2 * p) h2p)

/-- Finite products of affine linear observables of a Gaussian measure are integrable,
including real or complex observables and the empty product. -/
theorem integrable_prod_clm (μ : Measure E) [IsGaussian μ]
    {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι) (L : ι → E →L[ℝ] 𝕜) (c : ι → 𝕜) :
    Integrable (fun x ↦ ∏ i ∈ s, (L i x + c i)) μ :=
  TauCeti.integrable_fun_prod_of_memLp_card fun i _ ↦
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).1
      (IsGaussian.memLp_id (μ.map (L i)) _ (by simp))).add (memLp_const (c i))

/-- An affine linear observable times a finite product of affine linear observables is
integrable under a Gaussian measure, for real or complex observables. -/
theorem integrable_clm_add_mul_prod (μ : Measure E) [IsGaussian μ] {ι 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (L₀ : E →L[ℝ] 𝕜) (c₀ : 𝕜) (L : ι → E →L[ℝ] 𝕜) (c : ι → 𝕜) :
    Integrable (fun x ↦ (L₀ x + c₀) * ∏ i ∈ s, (L i x + c i)) μ := by
  simpa [Finset.prod_insertNone] using
    integrable_prod_clm μ s.insertNone (fun i ↦ i.elim L₀ L) (fun i ↦ i.elim c₀ c)

/-- A polynomial in linear observables is integrable under a Gaussian measure, for real or complex
observables. -/
theorem integrable_eval_clm (μ : Measure E) [IsGaussian μ] {ι 𝕜 : Type*} [RCLike 𝕜]
    (L : ι → E →L[ℝ] 𝕜) (P : MvPolynomial ι 𝕜) :
    Integrable (fun x ↦ MvPolynomial.eval (fun i ↦ L i x) P) μ := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    simp only [MvPolynomial.eval_monomial, s.prod_pow_eq_prod_sigma]
    simpa using (integrable_prod_clm μ (s.support.sigma fun i ↦ Finset.range (s i))
      (fun a ↦ L a.1) 0).const_mul c
  | add P Q hP hQ => simpa [Pi.add_def] using hP.add hQ

variable [CompleteSpace E] [SecondCountableTopology E]

/-- The `2n`th centered moment of a linear observable of a Gaussian measure is
`Varⁿ (2n - 1)‼`, with the variance expressed by the covariance bilinear form. -/
theorem integral_pow_two_mul_sub_dual (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E) (n : ℕ) :
    (∫ x, L (x - μ[id]) ^ (2 * n) ∂μ) =
      covarianceBilinDual μ L L ^ n * (2 * n - 1 : ℕ)‼ := by
  rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id]
  have hmean : μ[L] = L μ[id] :=
    L.integral_comp_comm (IsGaussian.integrable_id (μ := μ))
  calc
    _ = ∫ x, (x - μ[L]) ^ (2 * n) ∂gaussianReal μ[L] (Var[L; μ].toNNReal) := by
      rw [← IsGaussian.map_eq_gaussianReal L, integral_map (by fun_prop) (by fun_prop)]
      simp only [hmean, map_sub]
    _ = _ := by
      rw [TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg L μ)]

/-- The fourth centered mixed moment of four linear observables of a Gaussian measure
is the sum over their three pairings. No independence or nondegeneracy is assumed. -/
theorem integral_mul_mul_mul_sub_dual (μ : Measure E) [IsGaussian μ]
    (L₁ L₂ L₃ L₄ : StrongDual ℝ E) :
    (∫ x, L₁ (x - μ[id]) * L₂ (x - μ[id]) *
      L₃ (x - μ[id]) * L₄ (x - μ[id]) ∂μ) =
      covarianceBilinDual μ L₁ L₂ * covarianceBilinDual μ L₃ L₄ +
      covarianceBilinDual μ L₁ L₃ * covarianceBilinDual μ L₂ L₄ +
      covarianceBilinDual μ L₁ L₄ * covarianceBilinDual μ L₂ L₃ := by
  -- Eight signed fourth powers polarize the product of the four observables.
  let L : Fin 8 → StrongDual ℝ E :=
    ![L₁ + L₂ + L₃ + L₄, L₁ + L₂ + L₃ - L₄,
      L₁ + L₂ - L₃ + L₄, L₁ + L₂ - L₃ - L₄,
      L₁ - L₂ + L₃ + L₄, L₁ - L₂ + L₃ - L₄,
      L₁ - L₂ - L₃ + L₄, L₁ - L₂ - L₃ - L₄]
  let w : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]
  have hint (i : Fin 8) : Integrable (fun x ↦ L i (x - μ[id]) ^ 4) μ := by
    simpa [map_sub, sub_eq_add_neg] using integrable_prod_clm μ
      (Finset.univ : Finset (Fin 4)) (fun _ ↦ L i) (fun _ ↦ -L i μ[id])
  have hpolar :
      192 * (∫ x, L₁ (x - μ[id]) * L₂ (x - μ[id]) *
        L₃ (x - μ[id]) * L₄ (x - μ[id]) ∂μ) =
        ∑ i, w i * (∫ x, L i (x - μ[id]) ^ 4 ∂μ) := by
    calc
      _ = ∫ x, ∑ i, w i * L i (x - μ[id]) ^ 4 ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, L, w, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Matrix.cons_val_fin_one, add_zero,
          _root_.add_apply, _root_.sub_apply]
        ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ ↦ (hint i).const_mul (w i))]
        simp_rw [integral_const_mul]
  simp_rw [integral_pow_two_mul_sub_dual μ _ 2] at hpolar
  norm_num only [Nat.doubleFactorial] at hpolar
  -- Bilinearity and symmetry reduce the polarized variances to the three pairings.
  conv_rhs at hpolar =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, L, w, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, add_zero, map_add, map_sub,
      _root_.add_apply, _root_.sub_apply]
  simp only [covarianceBilinDual_comm (μ := μ) L₂ L₁,
    covarianceBilinDual_comm (μ := μ) L₃ L₁, covarianceBilinDual_comm (μ := μ) L₄ L₁,
    covarianceBilinDual_comm (μ := μ) L₃ L₂, covarianceBilinDual_comm (μ := μ) L₄ L₂,
    covarianceBilinDual_comm (μ := μ) L₄ L₃] at hpolar
  linear_combination hpolar / 192

end ProbabilityTheory.IsGaussian

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every shifted coordinate monomial is integrable under every multivariate Gaussian.
Taking `c = 0` gives raw monomials and taking `c = m` gives centered monomials.
No validity assumption on the covariance parameter is needed. -/
theorem integrable_prod_pow_sub_multivariateGaussian (m c : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (n : ι → ℕ) :
    Integrable (fun x ↦ ∏ i, (x i - c i) ^ n i) (multivariateGaussian m S) := by
  simpa [Fintype.prod_sigma, sub_eq_add_neg] using
    IsGaussian.integrable_prod_clm (multivariateGaussian m S)
      (Finset.univ : Finset (Σ i, Fin (n i)))
      (fun p ↦ EuclideanSpace.proj p.1) (fun p ↦ -c p.1)

/-- The fourth centered coordinate moment of a multivariate Gaussian, including repeated
coordinates and positive-semidefinite singular covariance matrices. -/
@[simp]
theorem integral_mul_mul_mul_sub_multivariateGaussian
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j k l : ι) :
    (∫ x, (x i - m i) * (x j - m j) * (x k - m k) * (x l - m l)
      ∂multivariateGaussian m S) = S i j * S k l + S i k * S j l + S i l * S j k := by
  have h := IsGaussian.integral_mul_mul_mul_sub_dual (multivariateGaussian m S)
    (EuclideanSpace.proj i) (EuclideanSpace.proj j)
    (EuclideanSpace.proj k) (EuclideanSpace.proj l)
  have hcov (i j : ι) : covarianceBilinDual (multivariateGaussian m S)
      (EuclideanSpace.proj i) (EuclideanSpace.proj j) = S i j := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    simpa only [EuclideanSpace.coe_proj] using covariance_eval_multivariateGaussian hS i j
  simp only [hcov] at h
  simpa using h

/-- Isserlis' fourth-moment identity for centered multivariate Gaussian coordinates. -/
@[simp]
theorem integral_mul_mul_mul_multivariateGaussian
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j k l : ι) :
    (∫ x, x i * x j * x k * x l ∂multivariateGaussian 0 S) =
      S i j * S k l + S i k * S j l + S i l * S j k := by
  simpa using integral_mul_mul_mul_sub_multivariateGaussian 0 hS i j k l

/-- The centered second coordinate moment of a multivariate Gaussian equals the corresponding entry
of its positive-semidefinite covariance parameter. -/
@[simp]
theorem integral_mul_sub_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    (∫ x, (x i - m i) * (x j - m j) ∂multivariateGaussian m S) = S i j := by
  simpa [covariance] using covariance_eval_multivariateGaussian (μ := m) hS i j

/-- The second coordinate moment of a centered multivariate Gaussian equals the corresponding entry
of its positive-semidefinite covariance parameter. -/
@[simp]
theorem integral_mul_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    (∫ x, x i * x j ∂multivariateGaussian 0 S) = S i j := by
  simpa [covariance] using
    covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j

/-- Covariance of two coordinate products under a centered multivariate Gaussian law:
`cov(xᵢ xⱼ, xₖ xₗ) = Sᵢₖ Sⱼₗ + Sᵢₗ Sⱼₖ`. -/
theorem covariance_mul_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j k l : ι) :
    cov[fun x : EuclideanSpace ℝ ι ↦ x i * x j,
        fun x ↦ x k * x l; multivariateGaussian 0 S] =
      S i k * S j l + S i l * S j k := by
  have hL2 (a b : ι) :
      MemLp (fun x : EuclideanSpace ℝ ι ↦ x a * x b) 2 (multivariateGaussian 0 S) :=
    IsGaussian.memLp_mul_dual _ (EuclideanSpace.proj a) (EuclideanSpace.proj b) 2 (by simp)
  rw [covariance_eq_sub (hL2 i j) (hL2 k l),
    Pi.mul_def, integral_mul_multivariateGaussian hS i j,
    integral_mul_multivariateGaussian hS k l]
  have hmul : (fun x : EuclideanSpace ℝ ι ↦ (x i * x j) * (x k * x l)) =
      fun x ↦ x i * x j * x k * x l := funext fun x ↦ by ring
  rw [hmul, integral_mul_mul_mul_multivariateGaussian hS i j k l]
  ring

/-- Covariance of two centered coordinate products under a multivariate Gaussian law:
`cov((xᵢ - mᵢ)(xⱼ - mⱼ), (xₖ - mₖ)(xₗ - mₗ)) = Sᵢₖ Sⱼₗ + Sᵢₗ Sⱼₖ`. -/
theorem covariance_mul_sub_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j k l : ι) :
    cov[fun x : EuclideanSpace ℝ ι ↦ (x i - m i) * (x j - m j),
        fun x ↦ (x k - m k) * (x l - m l); multivariateGaussian m S] =
      S i k * S j l + S i l * S j k := by
  have hmap : (multivariateGaussian 0 S).map (m + ·) = multivariateGaussian m S := by
    simpa using map_const_add_multivariateGaussian 0 S m
  rw [← hmap, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simpa using covariance_mul_multivariateGaussian hS i j k l

section StdGaussianInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A standard Gaussian linear observable belongs to every finite `Lᵖ` space. -/
theorem memLp_inner_stdGaussian (x : E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun y ↦ ⟪x, y⟫_ℝ) p (stdGaussian E) :=
  IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ x) p hp

/-- A standard Gaussian linear observable has mean zero. -/
@[simp]
theorem integral_inner_stdGaussian (x : E) : (∫ y, ⟪x, y⟫_ℝ ∂stdGaussian E) = 0 := by
  simpa using integral_strongDual_stdGaussian (innerSL ℝ x)

/-- The mean absolute value of a standard Gaussian linear observable. -/
theorem integral_abs_inner_stdGaussian (x : E) :
    (∫ y, |(⟪x, y⟫_ℝ)| ∂stdGaussian E) = Real.sqrt (2 / Real.pi) * ‖x‖ := by
  have hsqrt : Real.sqrt (2 * ‖x‖ ^ 2 / Real.pi) = Real.sqrt (2 / Real.pi) * ‖x‖ := by
    rw [show 2 * ‖x‖ ^ 2 / Real.pi = 2 / Real.pi * ‖x‖ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x)]
  simp_rw [real_inner_comm _ x]
  rw [← integral_map (f := fun t : ℝ ↦ |t|) (by fun_prop) (by fun_prop), map_inner_stdGaussian,
    integral_abs_gaussianReal]
  simpa using hsqrt

/-- The even moments of a standard Gaussian linear observable. -/
theorem integral_pow_two_mul_inner_stdGaussian (x : E) (n : ℕ) :
    (∫ y, ⟪x, y⟫_ℝ ^ (2 * n) ∂stdGaussian E) =
      ‖x‖ ^ (2 * n) * (2 * n - 1 : ℕ)‼ := by
  have h := IsGaussian.integral_pow_two_mul_sub_dual (stdGaussian E) (innerSL ℝ x) n
  rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
    variance_dual_stdGaussian, innerSL_apply_norm] at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero, innerSL_apply_apply, pow_mul] using h

/-- The second moment of a standard Gaussian linear observable. -/
theorem integral_sq_inner_stdGaussian (x : E) :
    (∫ y, ⟪x, y⟫_ℝ ^ 2 ∂stdGaussian E) = ‖x‖ ^ 2 := by
  simpa using integral_pow_two_mul_inner_stdGaussian x 1

/-- The fourth moment of a standard Gaussian linear observable. -/
theorem integral_pow_four_inner_stdGaussian (x : E) :
    (∫ y, ⟪x, y⟫_ℝ ^ 4 ∂stdGaussian E) = 3 * ‖x‖ ^ 4 := by
  simpa [Nat.doubleFactorial, mul_comm] using integral_pow_two_mul_inner_stdGaussian x 2

end StdGaussianInner

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
  {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- The fourth centered coordinate moment of a random vector with a multivariate Gaussian law.
Repeated coordinates and singular covariance matrices are allowed. -/
theorem integral_mul_mul_mul_sub_multivariateGaussian
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (i j k l : ι) :
    (∫ ω, (X ω i - m i) * (X ω j - m j) * (X ω k - m k) * (X ω l - m l) ∂P) =
      S i j * S k l + S i k * S j l + S i l * S j k := by
  calc
    _ = ∫ x, (x i - m i) * (x j - m j) * (x k - m k) * (x l - m l)
        ∂multivariateGaussian m S := hX.integral_comp (by fun_prop)
    _ = _ := TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian m hS i j k l

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- The centred fourth mixed moment of a jointly Gaussian pair of real random variables:
`E[(X - E X)² (Y - E Y)²] = Var X Var Y + 2 cov(X, Y)²`. Joint Gaussianity is required, and the
law may be degenerate. -/
theorem integral_sub_sq_mul_sub_sq (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    ∫ ω, (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2 ∂P =
      Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2 := by
  have := hXY.isGaussian_map
  have hm : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hXY.aemeasurable
  have h := IsGaussian.integral_mul_mul_mul_sub_dual (P.map fun ω ↦ (X ω, Y ω))
    (.fst ℝ ℝ ℝ) (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)
  have hmean : (P.map fun ω ↦ (X ω, Y ω))[id] = (P[X], P[Y]) := by
    rw [integral_map hm aestronglyMeasurable_id]
    exact integral_pair hXY.fst.integrable hXY.snd.integrable
  have hcov (L₁ L₂ : StrongDual ℝ (ℝ × ℝ)) :
      covarianceBilinDual (P.map fun ω ↦ (X ω, Y ω)) L₁ L₂ =
        cov[fun ω ↦ L₁ (X ω, Y ω), fun ω ↦ L₂ (X ω, Y ω); P] := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact covariance_map_fun (by fun_prop) (by fun_prop) hm
  simp only [hmean, hcov] at h
  rw [integral_map hm (by fun_prop)] at h
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub] at h
  rw [← covariance_self hXY.fst.aemeasurable, ← covariance_self hXY.snd.aemeasurable]
  convert h using 1
  · congr 1 with ω
    ring
  · ring

/-- The square of a real Gaussian random variable is square integrable. -/
theorem memLp_sq {X : Ω → ℝ} (hX : HasGaussianLaw X P) : MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  have h := (hX.memLp (p := 4) (by simp)).norm_rpow_div (q := 2) (by simp) (by simp)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rwa [((ENNReal.eq_div_iff (by simp) (by simp)).2 (by norm_num) : (2 : ℝ≥0∞) = 4 / 2).symm] at h

/-- The centred square of a real Gaussian random variable is square integrable. -/
theorem memLp_sub_integral_sq {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    MemLp (fun ω ↦ (X ω - P[X]) ^ 2) 2 P := by
  simpa only [← sub_eq_add_neg] using (hX.add_const (-P[X])).memLp_sq

/-- The covariance of the centred squares of a jointly Gaussian pair of real random variables is
twice the squared covariance: `cov((X - E X)², (Y - E Y)²) = 2 cov(X, Y)²`. -/
theorem covariance_sub_sq_sub_sq (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    cov[fun ω ↦ (X ω - P[X]) ^ 2, fun ω ↦ (Y ω - P[Y]) ^ 2; P] = 2 * cov[X, Y; P] ^ 2 := by
  have := hXY.isProbabilityMeasure
  rw [covariance_eq_sub hXY.fst.memLp_sub_integral_sq hXY.snd.memLp_sub_integral_sq, Pi.mul_def,
    integral_sub_sq_mul_sub_sq hXY, ← variance_eq_integral hXY.fst.aemeasurable,
    ← variance_eq_integral hXY.snd.aemeasurable]
  ring

end ProbabilityTheory.HasGaussianLaw

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}

/-- For a real Gaussian process, the variance of a finite sum of centred squares is twice the sum
of the squared covariances: `Var(∑_{i ∈ s} (X i - E X i)²) = 2 ∑_{i, j ∈ s} cov(X i, X j)²`. -/
theorem variance_sum_sub_sq (hX : IsGaussianProcess X P) (s : Finset ι) :
    Var[fun ω ↦ ∑ i ∈ s, (X i ω - P[X i]) ^ 2; P] =
      2 * ∑ i ∈ s, ∑ j ∈ s, cov[X i, X j; P] ^ 2 := by
  -- `IsGaussianProcess.isProbabilityMeasure` needs `Nonempty ι`, so the empty case comes first.
  cases isEmpty_or_nonempty ι
  · simp [Finset.eq_empty_of_isEmpty s, ← Pi.zero_def, variance_zero]
  have := hX.isProbabilityMeasure
  rw [variance_fun_sum' fun i _ ↦ (hX.hasGaussianLaw_eval i).memLp_sub_integral_sq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hX.hasGaussianLaw_prodMk.covariance_sub_sq_sub_sq

end ProbabilityTheory.IsGaussianProcess
