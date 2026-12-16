/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Fourth mixed moments of Gaussian laws

The fourth centered moment of four linear observables is the sum of the three products of
their pairwise covariances. The formula allows repeated observables and singular covariance.
For a multivariate Gaussian this gives the coordinate identity
`E[Zᵢ Zⱼ Zₖ Zₗ] = Sᵢⱼ Sₖₗ + Sᵢₖ Sⱼₗ + Sᵢₗ Sⱼₖ` for centered coordinates.

The linear-observable result is proved for Gaussian measures on real Banach spaces, then
specialized to the multivariate law and to standard Gaussian inner-product observables (mean
zero, `√(2 / π) ‖x‖` mean absolute value, `‖x‖²` second moment, `3 ‖x‖⁴` fourth moment, and
finite `Lᵖ` membership). Finite products of affine linear observables are integrable. Polarizing
the existing scalar fourth-moment formula avoids any invertibility requirement.

For a centred real Gaussian pair `(X, Y)` the identity gives Isserlis' formula for squares,
`cov(X², Y²) = 2 cov(X, Y)²` (`ProbabilityTheory.HasGaussianLaw.covariance_sq_sq`). Every power
`X ^ k` of a real Gaussian random variable, centred or not, is in `Lᵖ` for every finite `p`
(`ProbabilityTheory.HasGaussianLaw.memLp_pow`).

## References

* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika 12 (1918), 134–139.

`ProbabilityTheory.HasGaussianLaw.covariance_sq_sq` is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Geostatistics/Equivalence.lean`
(`covariance_sq_sq_of_hasGaussianLaw`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Nat

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

/-- Every power of a real Gaussian random variable is in `Lᵖ` for every finite `p`. -/
theorem memLp_pow (hX : HasGaussianLaw X P) (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ X ω ^ k) p P :=
  hX.memLp_comp_of_norm_le (g := fun x : ℝ ↦ x ^ k)
    ((continuous_pow k).comp_aestronglyMeasurable hX.aemeasurable.aestronglyMeasurable)
    (C := 1) (m := k)
    (fun x ↦ by
      simp only [norm_pow, Real.norm_eq_abs, one_mul]
      gcongr
      linarith)
    hp

/-- **Isserlis' theorem for squares.** If `(X, Y)` is jointly Gaussian and centered, then
`cov(X², Y²) = 2 cov(X, Y)²`. -/
theorem covariance_sq_sq (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : P[X] = 0)
    (hY : P[Y] = 0) :
    cov[fun ω ↦ X ω ^ 2, fun ω ↦ Y ω ^ 2; P] = 2 * cov[X, Y; P] ^ 2 := by
  have := hXY.isProbabilityMeasure
  have := hXY.isGaussian_map
  set μ := P.map fun ω ↦ (X ω, Y ω)
  have hm := hXY.aemeasurable
  let L₁ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hmean (L : StrongDual ℝ (ℝ × ℝ)) (h : ∫ ω, L (X ω, Y ω) ∂P = 0) : L μ[id] = 0 := by
    rw [← L.integral_comp_comm IsGaussian.integrable_id, ← h]
    exact integral_map hm L.continuous.aestronglyMeasurable
  have h₁ : L₁ μ[id] = 0 := hmean L₁ hX
  have h₂ : L₂ μ[id] = 0 := hmean L₂ hY
  have hcov (L L' : StrongDual ℝ (ℝ × ℝ)) : covarianceBilinDual μ L L' =
      cov[fun ω ↦ L (X ω, Y ω), fun ω ↦ L' (X ω, Y ω); P] := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact covariance_map_fun (by fun_prop) (by fun_prop) hm
  have h4 := IsGaussian.integral_mul_mul_mul_sub_dual μ L₁ L₁ L₂ L₂
  simp only [map_sub, h₁, h₂, sub_zero, hcov] at h4
  rw [integral_map hm (by fun_prop)] at h4
  have hXl := hXY.fst
  have hYl := hXY.snd
  rw [covariance_eq_sub (hXl.memLp_pow 2 ENNReal.ofNat_ne_top)
    (hYl.memLp_pow 2 ENNReal.ofNat_ne_top)]
  have hsq {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (h0 : P[Z] = 0) :
      ∫ ω, Z ω ^ 2 ∂P = cov[Z, Z; P] := by
    rw [covariance_eq_sub hZ.memLp_two hZ.memLp_two, h0, mul_zero, sub_zero]
    simp only [Pi.mul_apply, sq]
  simp only [Pi.mul_apply, hsq hXl hX, hsq hYl hY]
  simp only [L₁, L₂, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h4
  have he : (fun ω ↦ X ω ^ 2 * Y ω ^ 2) = fun ω ↦ X ω * X ω * Y ω * Y ω := by
    funext ω
    ring
  rw [he, h4]
  ring

end ProbabilityTheory.HasGaussianLaw
