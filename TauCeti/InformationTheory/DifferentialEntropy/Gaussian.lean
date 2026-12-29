/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Multivariate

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
maximum entropy** theorem: `h(μ) ≤ (1/2) log ((2πe)^d det Σ)`, with equality exactly when
`μ = N(∫ x dμ, Σ)` (`TauCeti.differentialEntropy_le_of_covMatrix`,
`TauCeti.differentialEntropy_eq_iff_eq_multivariateGaussian`). In particular
`h(N(m, S)) = (1/2) log ((2πe)^d det S)` (`TauCeti.differentialEntropy_multivariateGaussian`),
and a bound `∫ ‖x‖² dμ ≤ a` gives `h(μ) ≤ (d/2) log (2πe a / d)`
(`TauCeti.differentialEntropy_le_of_integral_norm_sq_le`).

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, Theorem 2.8 and its proof, and (2.18)–(2.20).
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory 57 (2011), 33–55, (6) and (7).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped RealInnerProductSpace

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
with a finite second moment and a positive definite covariance matrix `Σ`, the divergence of
`μ` from `N(∫ x dμ, Σ)` is `(1/2) log ((2πe)^d det Σ) - h(μ)` (Polyanskiy–Wu, proof of
Theorem 2.8). -/
theorem klDiv_multivariateGaussian_covMatrix [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hcov : (covMatrix μ).PosDef) :
    (klDiv μ (multivariateGaussian (∫ x, x ∂μ) (covMatrix μ)) : EReal) =
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) -
        differentialEntropy μ := by
  rw [klDiv_multivariateGaussian_eq_sub_differentialEntropy hμ hcov,
    log_det_add_integral_inner_covMatrix hμ hcov]

/-- **Gaussian maximum entropy.** A probability measure `μ` with a finite second moment and a
positive definite covariance matrix `Σ` has differential entropy at most
`(1/2) log ((2πe)^d det Σ)` (Polyanskiy–Wu, Theorem 2.8, (2.19); Rioul, (6)). -/
theorem differentialEntropy_le_of_covMatrix [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hcov : (covMatrix μ).PosDef) :
    differentialEntropy μ ≤
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) := by
  have h := differentialEntropy_le_log_det_add_integral_inner hμ hcov (∫ x, x ∂μ)
  rwa [log_det_add_integral_inner_covMatrix hμ hcov] at h

/-- **Equality in the Gaussian maximum entropy theorem.** A probability measure `μ` with a finite
second moment and a positive definite covariance matrix `Σ` has differential entropy
`(1/2) log ((2πe)^d det Σ)` if and only if it is the Gaussian law `N(∫ x dμ, Σ)`
(Polyanskiy–Wu, Theorem 2.8; Rioul, (7)). -/
theorem differentialEntropy_eq_iff_eq_multivariateGaussian [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hcov : (covMatrix μ).PosDef) :
    differentialEntropy μ =
        ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (covMatrix μ).det) / 2 : ℝ) : EReal) ↔
      μ = multivariateGaussian (∫ x, x ∂μ) (covMatrix μ) := by
  rw [← klDiv_eq_zero_iff, ← EReal.coe_ennreal_eq_zero,
    klDiv_multivariateGaussian_covMatrix hμ hcov]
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
  have hμ : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_two_id
  have hcov : (covMatrix (multivariateGaussian m S)).PosDef := by rwa [hS']
  have h := (differentialEntropy_eq_iff_eq_multivariateGaussian hμ hcov).mpr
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

end TauCeti
