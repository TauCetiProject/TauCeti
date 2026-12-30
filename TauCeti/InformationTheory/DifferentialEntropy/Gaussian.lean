/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.IsotropicPosition

/-!
# Differential entropy and Gaussian laws

For a probability measure `μ` on `EuclideanSpace ℝ ι` with a finite second moment and a
nondegenerate Gaussian law `N(m, S)`, the divergence of `μ` from `N(m, S)` is

`klDiv μ N(m, S) = (1/2) log ((2π)^d det S) + (1/2) ∫ ⟪x - m, S⁻¹ (x - m)⟫ dμ(x) - h(μ)`

in `EReal`, with `d` the dimension and `h` the differential entropy
(`TauCeti.klDiv_multivariateGaussian_eq_sub_differentialEntropy`). Both sides are `⊤` exactly when
`h(μ) = ⊥`, for instance when `μ` has no density
(`TauCeti.differentialEntropy_of_not_absolutelyContinuous`). Since the divergence is nonnegative,
`h(μ) ≤ (1/2) log ((2π)^d det S) + (1/2) ∫ ⟪x - m, S⁻¹ (x - m)⟫ dμ(x)`
(`TauCeti.differentialEntropy_le_log_det_add_integral_inner`), and in particular `h(μ) ≠ ⊤`
(`TauCeti.differentialEntropy_ne_top`). The identity comes from writing
`N(m, S)` as Lebesgue measure tilted by `x ↦ -⟪x - m, S⁻¹ (x - m)⟫ / 2`
(`TauCeti.Probability.multivariateGaussian_eq_tilted`) and changing the reference measure of the
Boltzmann entropy (`TauCeti.klDiv_tilted_eq_boltzmannEntropy`). Against the standard Gaussian it
reads `klDiv μ N(0, 1) = (d log (2π) + ∫ ‖x‖² dμ) / 2 - h(μ)`
(`TauCeti.klDiv_multivariateGaussian_zero_one`).

Taking for `m` the mean of `μ` and for `S` its covariance matrix `Σ`, the quadratic term is
`d / 2`, so the divergence from the Gaussian with the same first two moments is the gap
`(1/2) log ((2πe)^d det Σ) - h(μ)` (`TauCeti.klDiv_multivariateGaussian_covMatrix`). Since
the divergence is nonnegative and vanishes only between equal laws, this gives the **Gaussian
maximum entropy** theorem: `h(μ) ≤ (1/2) log ((2πe)^d det Σ)`
(`TauCeti.differentialEntropy_le_of_covMatrix`; for singular `Σ` the entropy is `⊥`), with equality
for positive definite `Σ` exactly when `μ = N(∫ x dμ, Σ)`
(`TauCeti.differentialEntropy_eq_iff_eq_multivariateGaussian`). In particular
`h(N(m, S)) = (1/2) log ((2πe)^d det S)` (`TauCeti.differentialEntropy_multivariateGaussian`),
and a bound `∫ ‖x‖² dμ ≤ a` gives `h(μ) ≤ (d/2) log (2πe a / d)`
(`TauCeti.differentialEntropy_le_of_integral_norm_sq_le`).

The one-dimensional case is also stated for laws on `ℝ`, so that it applies to the named
distributions on the line. For a probability measure `ρ` on `ℝ` with a finite second moment and
`v ≠ 0`, `klDiv ρ N(m, v) = (1/2) log (2πv) + (1/(2v)) ∫ (x - m)² dρ(x) - h(ρ)`
(`TauCeti.klDiv_gaussianReal_eq_sub_differentialEntropy`); it is transported along the
volume-preserving inclusion of the coordinate. Hence `h(ρ) ≤ (1/2) log (2πe Var ρ)`, with equality
exactly for Gaussian laws when `Var ρ > 0` (`TauCeti.differentialEntropy_le_of_variance`,
`TauCeti.differentialEntropy_eq_iff_eq_gaussianReal`), and `h(N(m, v)) = (1/2) log (2πe v)`
(`TauCeti.differentialEntropy_gaussianReal`).

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, Theorem 2.8 and its proof, and (2.18)–(2.20).
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory 57 (2011), 33–55, (6) and (7).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {S : Matrix ι ι ℝ}

/-- **Divergence from a Gaussian law.** For a probability measure `μ` with a finite second
moment and a positive definite `S`,
`klDiv μ N(m, S) = (1/2) log ((2π)^d det S) + (1/2) ∫ ⟪x - m, S⁻¹ (x - m)⟫ dμ - h(μ)` in `EReal`,
where `d` is the dimension; both sides are `⊤` exactly when `h(μ) = ⊥`, in particular when `μ`
has no density (Polyanskiy–Wu, proof of Theorem 2.8). -/
theorem klDiv_multivariateGaussian_eq_sub_differentialEntropy [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    (klDiv μ (multivariateGaussian m S) : EReal) =
      ((Real.log ((2 * π) ^ Fintype.card ι * S.det) / 2 +
        (∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂μ) / 2 : ℝ) : EReal) -
        differentialEntropy μ := by
  set q : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ with hq
  set C := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) with hC_def
  have hdet := hS.det_pos
  have hf : Integrable (fun x ↦ exp (-q x / 2)) volume :=
    Probability.integrable_exp_neg_inner_div_two hS m
  have hZ : ∫ x, exp (-q x / 2) = C⁻¹ := Probability.integral_exp_neg_inner_div_two hS m
  have hv : MemLp (fun x ↦ x - m) 2 μ := hμ.sub (memLp_const m)
  have hqμ : Integrable q μ := by
    simpa only [hq, real_inner_comm] using hv.integrable_inner_toEuclideanLin S⁻¹
  have hlog : Real.log C⁻¹ = Real.log ((2 * π) ^ Fintype.card ι * S.det) / 2 := by
    rw [hC_def, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hdet,
      Real.log_mul (by positivity) hdet.ne', Real.log_pow]
    ring
  have h := klDiv_tilted_eq_boltzmannEntropy (m := volume) hf (hqμ.neg.div_const 2)
  rw [← Probability.multivariateGaussian_eq_tilted hS m, hZ, hlog, probReal_univ,
    integral_div, integral_neg] at h
  rw [h, differentialEntropy_eq_neg_boltzmannEntropy]
  generalize boltzmannEntropy volume μ = e
  induction e using EReal.rec with
  | bot => simp
  | top =>
    rw [← EReal.coe_one, EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe,
      EReal.top_sub_coe]
    simp
  | coe e => norm_cast; ring

/-- **Gibbs bound against a Gaussian law.** For a probability measure `μ` with a finite second
moment and a positive definite `S`,
`h(μ) ≤ (1/2) log ((2π)^d det S) + (1/2) ∫ ⟪x - m, S⁻¹ (x - m)⟫ dμ`, where `d` is the dimension,
since `klDiv μ N(m, S)` is nonnegative. -/
theorem differentialEntropy_le_log_det_add_integral_inner [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    differentialEntropy μ ≤
      ((Real.log ((2 * π) ^ Fintype.card ι * S.det) / 2 +
        (∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂μ) / 2 : ℝ) : EReal) := by
  have h := EReal.coe_ennreal_nonneg (klDiv μ (multivariateGaussian m S))
  rwa [klDiv_multivariateGaussian_eq_sub_differentialEntropy hμ hS m,
    EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))] at h

omit [DecidableEq ι] in
/-- The differential entropy of a probability measure with a finite second moment is not `⊤`. It is
`⊥` when the measure has no density
(`TauCeti.differentialEntropy_of_not_absolutelyContinuous`). -/
theorem differentialEntropy_ne_top [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    differentialEntropy μ ≠ ⊤ := by
  classical
  exact ((differentialEntropy_le_log_det_add_integral_inner hμ Matrix.PosDef.one 0).trans_lt
    (EReal.coe_lt_top _)).ne

/-- **Divergence from the standard Gaussian law.** For a probability measure `μ` with a finite
second moment, `klDiv μ N(0, 1) = (d log (2π) + ∫ ‖x‖² dμ) / 2 - h(μ)` in `EReal`, where `d` is
the dimension. -/
theorem klDiv_multivariateGaussian_zero_one [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    (klDiv μ (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) : EReal) =
      (((Fintype.card ι * Real.log (2 * π) + ∫ x, ‖x‖ ^ 2 ∂μ) / 2 : ℝ) : EReal) -
        differentialEntropy μ := by
  rw [klDiv_multivariateGaussian_eq_sub_differentialEntropy hμ Matrix.PosDef.one 0]
  simp [Real.log_pow, add_div]

/-- At the mean and covariance matrix `Σ` of `μ`, the quadratic term is `tr (Σ⁻¹ Σ) / 2 = d / 2`,
which turns `2π` into `2πe`. -/
private theorem log_det_add_integral_inner_covMatrix [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hcov : (covMatrix μ).PosDef) :
    Real.log ((2 * π) ^ Fintype.card ι * (covMatrix μ).det) / 2 +
        (∫ x, ⟪x - ∫ y, y ∂μ, (covMatrix μ)⁻¹.toEuclideanLin (x - ∫ y, y ∂μ)⟫ ∂μ) / 2 =
      Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 := by
  have htr : ∫ x, ⟪x - ∫ y, y ∂μ, (covMatrix μ)⁻¹.toEuclideanLin (x - ∫ y, y ∂μ)⟫ ∂μ =
      Fintype.card ι := by
    rw [← Matrix.trace_one, ← Matrix.nonsing_inv_mul _ hcov.det_pos.ne'.isUnit,
      ← integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hμ]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  have hpos : 0 < (2 * π) ^ Fintype.card ι * (covMatrix μ).det := by
    have := hcov.det_pos
    positivity
  have hsplit : (2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det =
      exp (Fintype.card ι) * ((2 * π) ^ Fintype.card ι * (covMatrix μ).det) := by
    rw [mul_pow, ← Real.exp_one_pow]
    ring
  rw [htr, hsplit, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

/-- **The entropy gap to the Gaussian with the same moments.** For a probability measure `μ`
with a positive definite covariance matrix `Σ`, the divergence of `μ` from `N(∫ x dμ, Σ)` is
`(1/2) log ((2πe)^d det Σ) - h(μ)` (Polyanskiy–Wu, proof of Theorem 2.8). The second moment is then
finite (`TauCeti.memLp_id_two_of_covMatrix_diag_ne_zero`). -/
theorem klDiv_multivariateGaussian_covMatrix [IsProbabilityMeasure μ]
    (hcov : (covMatrix μ).PosDef) :
    (klDiv μ (multivariateGaussian (∫ x, x ∂μ) (covMatrix μ)) : EReal) =
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) -
        differentialEntropy μ := by
  have hμ : MemLp id 2 μ := memLp_id_two_of_covMatrix_diag_ne_zero fun _ ↦ hcov.diag_pos.ne'
  rw [klDiv_multivariateGaussian_eq_sub_differentialEntropy hμ hcov,
    log_det_add_integral_inner_covMatrix hμ hcov]

/-- **Gaussian maximum entropy.** A probability measure `μ` with a finite second moment and
covariance matrix `Σ` has differential entropy at most `(1/2) log ((2πe)^d det Σ)`
(Polyanskiy–Wu, Theorem 2.8, (2.19); Rioul, (6)). When `Σ` is singular, `μ` has no density and its
entropy is `⊥`. -/
theorem differentialEntropy_le_of_covMatrix [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    differentialEntropy μ ≤
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) := by
  by_cases hac : μ ≪ volume
  · have hcov := posDef_covMatrix_of_absolutelyContinuous (IsProbabilityMeasure.ne_zero μ) hμ hac
    have h := differentialEntropy_le_log_det_add_integral_inner hμ hcov (∫ x, x ∂μ)
    rwa [log_det_add_integral_inner_covMatrix hμ hcov] at h
  · rw [differentialEntropy_of_not_absolutelyContinuous hac]
    exact bot_le

/-- **Equality in the Gaussian maximum entropy theorem.** A probability measure `μ` with a positive
definite covariance matrix `Σ` has differential entropy `(1/2) log ((2πe)^d det Σ)` if and only if
it is the Gaussian law `N(∫ x dμ, Σ)` (Polyanskiy–Wu, Theorem 2.8; Rioul, (7)). -/
theorem differentialEntropy_eq_iff_eq_multivariateGaussian [IsProbabilityMeasure μ]
    (hcov : (covMatrix μ).PosDef) :
    differentialEntropy μ =
        ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) ↔
      μ = multivariateGaussian (∫ x, x ∂μ) (covMatrix μ) := by
  rw [← klDiv_eq_zero_iff, ← EReal.coe_ennreal_eq_zero,
    klDiv_multivariateGaussian_covMatrix hcov]
  generalize differentialEntropy μ = e
  induction e using EReal.rec with
  | bot => simp
  | top => simp
  | coe e =>
    norm_cast
    rw [sub_eq_zero, eq_comm]

/-- **Differential entropy of a Gaussian law.** For positive definite `S`,
`h(N(m, S)) = (1/2) log ((2πe)^d det S)` (Polyanskiy–Wu, (2.18)). -/
theorem differentialEntropy_multivariateGaussian (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    differentialEntropy (multivariateGaussian m S) =
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * S.det) / 2 : ℝ) : EReal) := by
  have hS' := Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have hcov : (covMatrix (multivariateGaussian m S)).PosDef := by rwa [hS']
  have h := (differentialEntropy_eq_iff_eq_multivariateGaussian hcov).mpr
    (by rw [integral_id_multivariateGaussian, hS'])
  rwa [hS'] at h

omit [DecidableEq ι] in
/-- **Maximum entropy under a second moment bound.** A probability measure `μ` with
`∫ ‖x‖² dμ ≤ a` has differential entropy at most `(d/2) log (2πe a / d)`, with `d` the dimension
(Polyanskiy–Wu, (2.20)). When `a ≤ 0` and `d ≥ 1` the measure is the point mass at `0`, whose
entropy is `⊥`; when `d = 0` both sides are `0`. -/
theorem differentialEntropy_le_of_integral_norm_sq_le [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a : ℝ} (h : ∫ x, ‖x‖ ^ 2 ∂μ ≤ a) :
    differentialEntropy μ ≤
      ((Fintype.card ι / 2 * Real.log (2 * π * exp 1 * a / Fintype.card ι) : ℝ) : EReal) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    simpa [Subsingleton.elim _ (0 : EuclideanSpace ℝ ι)] using
      differentialEntropy_le_log_det_add_integral_inner hμ Matrix.PosDef.one 0
  | inr _ =>
    rcases le_or_gt a 0 with ha | ha
    · -- A vanishing second moment forces `μ = δ₀`, which has no density.
      have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ := by
        simpa using hμ.integrable_norm_pow' (p := 2)
      have h0 : ∀ᵐ x ∂μ, x = 0 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hint).1
          (le_antisymm (h.trans ha) (integral_nonneg fun x ↦ by positivity))] with x hx
        simpa using hx
      have hac : ¬ μ ≪ volume := fun hac ↦ by
        have h1 : ∀ᵐ x ∂μ, x ≠ (0 : EuclideanSpace ℝ ι) :=
          hac.ae_le (compl_mem_ae_iff.2 (measure_singleton 0))
        obtain ⟨x, hx0, hx1⟩ := (h0.and h1).exists
        exact hx1 hx0
      rw [differentialEntropy_of_not_absolutelyContinuous hac]
      exact bot_le
    -- Otherwise compare with the isotropic Gaussian `N(0, (a / d) • 1)`.
    set d : ℝ := (Fintype.card ι : ℝ) with hd_def
    have hd : 0 < d := by rw [hd_def]; exact_mod_cast Fintype.card_pos
    set c := a / d with hc_def
    have hc : 0 < c := div_pos ha hd
    have hS : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc
    refine (differentialEntropy_le_log_det_add_integral_inner hμ hS 0).trans
      (EReal.coe_le_coe_iff.mpr ?_)
    have hq (x : EuclideanSpace ℝ ι) :
        ⟪x - 0, (c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - 0)⟫ = c⁻¹ * ‖x‖ ^ 2 := by
      rw [Matrix.nonsing_inv_smul, inv_one]
      simp [real_inner_smul_right]
    simp_rw [hq]
    rw [integral_const_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← mul_pow,
      Real.log_pow, ← hd_def]
    have hlog : Real.log (2 * π * exp 1 * a / d) = 1 + Real.log (2 * π * c) := by
      rw [show 2 * π * exp 1 * a / d = exp 1 * (2 * π * c) by rw [hc_def]; ring,
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hI : c⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ ≤ d := by
      calc c⁻¹ * ∫ x, ‖x‖ ^ 2 ∂μ ≤ c⁻¹ * a := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
        _ = d := by rw [hc_def]; field_simp
    rw [hlog]
    linarith

/-! ### Laws on the real line -/

section Real

variable {ρ : Measure ℝ}

/-- The volume-preserving coordinate equivalence `ℝ ≃ᵐ EuclideanSpace ℝ Unit`, along which the
theorems for `EuclideanSpace` are transported to `ℝ`. -/
private noncomputable def coordEquiv : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
  (OrthonormalBasis.singleton Unit ℝ).measurableEquiv

private theorem coe_coordEquiv :
    (coordEquiv : ℝ → EuclideanSpace ℝ Unit) = EuclideanSpace.single () := by
  ext x i
  simp [coordEquiv, OrthonormalBasis.measurableEquiv]

private theorem differentialEntropy_map_coordEquiv (ρ : Measure ℝ) :
    differentialEntropy (ρ.map coordEquiv) = differentialEntropy ρ :=
  differentialEntropy_map_of_measurePreserving _
    (OrthonormalBasis.singleton Unit ℝ).measurePreserving_measurableEquiv ρ

private theorem memLp_id_map_coordEquiv (hρ : MemLp id 2 ρ) :
    MemLp id 2 (ρ.map coordEquiv) := by
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact hρ.of_le (by fun_prop) (.of_forall fun x ↦ by simp [coe_coordEquiv])

/-- **Divergence from a Gaussian law on the line.** For a probability measure `ρ` on `ℝ` with a
finite second moment and a variance `v ≠ 0`,
`klDiv ρ N(m, v) = (1/2) log (2πv) + (1/(2v)) ∫ (x - m)² dρ - h(ρ)` in `EReal`; both sides are `⊤`
exactly when `h(ρ) = ⊥` (Polyanskiy–Wu, proof of Theorem 2.8). -/
theorem klDiv_gaussianReal_eq_sub_differentialEntropy [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (klDiv ρ (gaussianReal m v) : EReal) =
      ((Real.log (2 * π * v) / 2 + (∫ x, (x - m) ^ 2 ∂ρ) / (2 * v) : ℝ) : EReal) -
        differentialEntropy ρ := by
  set e := coordEquiv
  have he : (e : ℝ → EuclideanSpace ℝ Unit) = EuclideanSpace.single () := coe_coordEquiv
  have hS : ((v : ℝ) • (1 : Matrix Unit Unit ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hG : (gaussianReal m v).map e =
      multivariateGaussian (e m) ((v : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
    rw [EuclideanSpace.multivariateGaussian_eq_map_single, he]
    simp
  have hq : ∫ x, ⟪x - e m, ((v : ℝ) • (1 : Matrix Unit Unit ℝ))⁻¹.toEuclideanLin (x - e m)⟫
      ∂(ρ.map e) = (∫ x, (x - m) ^ 2 ∂ρ) / v := by
    rw [integral_map_equiv, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hnorm : ‖e x - e m‖ ^ 2 = (x - m) ^ 2 := by
      simp [he, EuclideanSpace.norm_sq_eq]
    beta_reduce
    rw [Matrix.inner_toEuclideanLin_smul_one_inv, RCLike.ofReal_real_eq_id, id_eq, hnorm]
  rw [← Measure.klDiv_map_measurableEquiv _ _ e, hG,
    klDiv_multivariateGaussian_eq_sub_differentialEntropy (memLp_id_map_coordEquiv hρ) hS, hq,
    differentialEntropy_map_coordEquiv]
  simp [div_div, mul_comm (v : ℝ) 2]

/-- **The entropy gap to the Gaussian with the same mean and variance.** For a probability measure
`ρ` on `ℝ` with positive variance, the divergence of `ρ` from `N(∫ x dρ, Var ρ)` is
`(1/2) log (2πe Var ρ) - h(ρ)`. The second moment is then finite, since `Var[id; ρ]` is `0`
otherwise. -/
theorem klDiv_gaussianReal_variance [IsProbabilityMeasure ρ] (hv : 0 < Var[id; ρ]) :
    (klDiv ρ (gaussianReal (∫ x, x ∂ρ) Var[id; ρ].toNNReal) : EReal) =
      ((Real.log (2 * π * exp 1 * Var[id; ρ]) / 2 : ℝ) : EReal) - differentialEntropy ρ := by
  have hρ : MemLp id 2 ρ := memLp_two_of_variance_ne_zero aestronglyMeasurable_id hv.ne'
  have hlog : Real.log (2 * π * exp 1 * Var[id; ρ]) = Real.log (2 * π * Var[id; ρ]) + 1 := by
    rw [mul_right_comm, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have hvar : ∫ x, (x - ∫ y, y ∂ρ) ^ 2 ∂ρ = Var[id; ρ] :=
    (variance_eq_integral hρ.aestronglyMeasurable.aemeasurable).symm
  rw [klDiv_gaussianReal_eq_sub_differentialEntropy hρ _ (Real.toNNReal_pos.2 hv).ne',
    Real.coe_toNNReal _ hv.le, hvar, hlog]
  congr 2
  field_simp

/-- **Gaussian maximum entropy on the line.** A probability measure `ρ` on `ℝ` with a finite second
moment has differential entropy at most `(1/2) log (2πe Var ρ)`. For `Var ρ = 0` the measure is a
point mass, whose entropy is `⊥` (Polyanskiy–Wu, Theorem 2.8; Rioul, (6)). -/
theorem differentialEntropy_le_of_variance [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ) :
    differentialEntropy ρ ≤ ((Real.log (2 * π * exp 1 * Var[id; ρ]) / 2 : ℝ) : EReal) := by
  have hcov : (covMatrix (ρ.map coordEquiv)).det = Var[id; ρ] := by
    have he : (coordEquiv : ℝ → EuclideanSpace ℝ Unit) =
        fun u ↦ u • EuclideanSpace.single () (1 : ℝ) := by
      ext x i
      simp [coe_coordEquiv]
    rw [he, covMatrix_map_smul_const]
    simp [Matrix.vecMulVec_apply]
  have h := differentialEntropy_le_of_covMatrix (memLp_id_map_coordEquiv hρ)
  rwa [differentialEntropy_map_coordEquiv, hcov, Fintype.card_unit, pow_one] at h

/-- **Equality in the Gaussian maximum entropy theorem on the line.** A probability measure `ρ` on
`ℝ` with positive variance has differential entropy `(1/2) log (2πe Var ρ)` if and only if it is the
Gaussian law `N(∫ x dρ, Var ρ)` (Polyanskiy–Wu, Theorem 2.8; Rioul, (7)). -/
theorem differentialEntropy_eq_iff_eq_gaussianReal [IsProbabilityMeasure ρ]
    (hv : 0 < Var[id; ρ]) :
    differentialEntropy ρ = ((Real.log (2 * π * exp 1 * Var[id; ρ]) / 2 : ℝ) : EReal) ↔
      ρ = gaussianReal (∫ x, x ∂ρ) Var[id; ρ].toNNReal := by
  rw [← klDiv_eq_zero_iff, ← EReal.coe_ennreal_eq_zero, klDiv_gaussianReal_variance hv,
    ← EReal.neg_eq_zero_iff, EReal.neg_coe_sub, EReal.sub_coe_eq_iff_eq_add_coe, zero_add]

/-- **Differential entropy of a Gaussian law on the line.** For `v ≠ 0`,
`h(N(m, v)) = (1/2) log (2πe v)` (Polyanskiy–Wu, (2.18)). -/
theorem differentialEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) =
      ((Real.log (2 * π * exp 1 * v) / 2 : ℝ) : EReal) := by
  have h := (differentialEntropy_eq_iff_eq_gaussianReal (ρ := gaussianReal m v)
    (by simpa [pos_iff_ne_zero] using hv)).2 (by simp)
  simpa using h

end Real

end TauCeti
