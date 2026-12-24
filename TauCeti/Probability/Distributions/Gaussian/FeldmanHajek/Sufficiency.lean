/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.SqrtRange
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import TauCeti.Probability.Distributions.Gaussian.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.VectorSeries

/-!
# Feldman–Hájek: a sufficient condition for the equivalence of Gaussian measures

Let `μ` and `ν` be Gaussian measures on a separable real Hilbert space `H` with means `m₁`, `m₂`
and covariance operators `C₁`, `C₂`, and let `R₁ = C₁^{1/2}` and `R₂ = C₂^{1/2}`. If `R₁` and `R₂`
have the same range, `m₁ - m₂` lies in it, and `T = S S† - P` is Hilbert–Schmidt, where `R₂ = R₁ S`
and `P` is the orthogonal projection onto `(ker R₁)ᗮ`, then `μ` and `ν` are equivalent
(`ProbabilityTheory.IsGaussian.equivalent_of_hilbertSchmidtEnergy_ne_top`).

The compact symmetric operator `T` has an orthonormal basis of eigenvectors `eₙ`, with
eigenvalues `tₙ > -1` and `∑ tₙ² < ∞`. Write `m₂ - m₁ = R₁ d`. In the random series
`m₁ + ∑ xₙ R₁ eₙ`, independent coordinates `xₙ` of law `N(0, 1)` give the law `μ`, and
independent coordinates of law `N(⟪d, eₙ⟫, 1 + tₙ)` give the law `ν`. The laws of the coordinates
are equivalent by Kakutani's theorem, and both measures are their images under one map.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13, p. 531.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
-/

public section

open MeasureTheory TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A Hilbert–Schmidt symmetric operator `T` on a separable Hilbert space, with `1 + T` positive
on nonzero vectors, is diagonal in an orthonormal basis padded by zeros to a sequence `eₙ`: the
eigenvalues `tₙ` are square summable, `1 + tₙ > 0`, and Parseval's identity holds for `eₙ`. The
values of any Hilbert–Schmidt operator `R` at the `eₙ` are square summable. -/
private theorem exists_eigensequence [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {ι : Type*} {b : HilbertBasis ι ℝ H}
    (hHS : T.hilbertSchmidtEnergy b ≠ ∞) (hpos : ∀ x, x ≠ 0 → 0 < ⟪T x, x⟫ + ‖x‖ ^ 2)
    {R : H →L[ℝ] H} (hR : R.hilbertSchmidtEnergy b ≠ ∞) :
    ∃ (e : ℕ → H) (t : ℕ → ℝ), (∀ n, T (e n) = t n • e n) ∧ (∀ n, 0 < 1 + t n) ∧
      (Summable fun n ↦ t n ^ 2) ∧ (Summable fun n ↦ ‖R (e n)‖ ^ 2) ∧
        ∀ x y, HasSum (fun n ↦ ⟪x, e n⟫ * ⟪e n, y⟫) ⟪x, y⟫ := by
  obtain ⟨s, c, lam, hcs, hc⟩ := exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_of_hilbertSchmidtEnergy_ne_top hHS) hT
  have hc (i : s) : T (c i) = lam i • c i := by
    rw [hcs]
    exact Module.End.mem_eigenspace_iff.1 (hc i).1
  have : Countable s := c.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := exists_injective_nat s
  have hc1 (i : s) : ‖c i‖ = 1 := c.orthonormal.1 i
  -- Extend the basis and the eigenvalues by zero along an injection of the index set into `ℕ`.
  let e : ℕ → H := Function.extend f c 0
  let t : ℕ → ℝ := Function.extend f lam 0
  have he (i : s) : e (f i) = c i := hf.extend_apply _ _ i
  have ht (i : s) : t (f i) = lam i := hf.extend_apply _ _ i
  have he0 {n : ℕ} (hn : n ∉ Set.range f) : e n = 0 := Function.extend_apply' _ _ _ hn
  have ht0 {n : ℕ} (hn : n ∉ Set.range f) : t n = 0 := Function.extend_apply' _ _ _ hn
  refine ⟨e, t, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_, fun x y ↦ ?_⟩
  · by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn
      rw [he, ht, hc]
    · rw [he0 hn, map_zero, smul_zero]
  · by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn
      have h := hpos (c i) (c.orthonormal.ne_zero i)
      rwa [hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hc1, one_pow, mul_one, ← ht,
        add_comm] at h
    · rw [ht0 hn, add_zero]
      exact one_pos
  · refine (hf.summable_iff fun n hn ↦ by rw [ht0 hn, zero_pow two_ne_zero]).1 ?_
    rw [T.hilbertSchmidtEnergy_indep b c, hilbertSchmidtEnergy_ne_top_iff_summable] at hHS
    refine hHS.congr fun i ↦ ?_
    simp [ht, hc, norm_smul, hc1]
  · refine (hf.summable_iff fun n hn ↦ by rw [he0 hn]; simp).1 ?_
    rw [R.hilbertSchmidtEnergy_indep b c, hilbertSchmidtEnergy_ne_top_iff_summable] at hR
    exact hR.congr fun i ↦ by rw [Function.comp_apply, he]
  · refine (hf.hasSum_iff fun n hn ↦ by rw [he0 hn]; simp).1 ?_
    simpa only [Function.comp_def, he] using c.hasSum_inner_mul_inner x y

namespace ProbabilityTheory.IsGaussian

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Two Gaussian measures as laws of one random series.** Let `R` be a self-adjoint operator and
`T` an operator that is diagonal in the sequence `eₙ` with eigenvalues `tₙ` as in
`exists_eigensequence`. If `μ` has covariance form `‖R h‖²` and `ν` has covariance form
`‖R h‖² + ⟪T R h, R h⟫`, and the difference of the means is `R d`, then `μ` and `ν` are the laws of
`m₁ + ∑ xₙ R eₙ` under independent coordinates of laws `N(0, 1)` and `N(-⟪d, eₙ⟫, 1 + tₙ)`, and
`μ` and `ν` are equivalent. -/
private theorem equivalent_of_eigensequence {μ ν : Measure H} [IsGaussian μ]
    [IsGaussian ν] {R T : H →L[ℝ] H} (hR : adjoint R = R)
    {e : ℕ → H} {t : ℕ → ℝ} (he : ∀ n, T (e n) = t n • e n) (ht : ∀ n, 0 < 1 + t n)
    (hts : Summable fun n ↦ t n ^ 2) (hRe : Summable fun n ↦ ‖R (e n)‖ ^ 2)
    (hpars : ∀ x y, HasSum (fun n ↦ ⟪x, e n⟫ * ⟪e n, y⟫) ⟪x, y⟫)
    (hμ : ∀ h, covarianceBilin μ h h = ‖R h‖ ^ 2)
    (hν : ∀ h, covarianceBilin ν h h = ‖R h‖ ^ 2 + ⟪T (R h), R h⟫) {d : H}
    (hd : R d = ∫ x, x ∂μ - ∫ x, x ∂ν) : μ ≪ ν ∧ ν ≪ μ := by
  -- The coordinates of `h` along the terms `R eₙ` of the series.
  have hcoord (h : H) (n : ℕ) : ⟪h, R (e n)⟫ = ⟪R h, e n⟫ := by
    rw [← adjoint_inner_left, hR]
  have hw (n : ℕ) : ((1 + t n).toNNReal : ℝ) = 1 + t n := Real.coe_toNNReal _ (ht n).le
  have hw0 (n : ℕ) : (1 + t n).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (ht n)).ne'
  have hds : Summable fun n ↦ (0 - ⟪-d, e n⟫) ^ 2 :=
    (hpars (-d) (-d)).summable.congr fun n ↦ by
      rw [real_inner_comm (-d) (e n), zero_sub, neg_sq, sq]
  have hts' : Summable fun n ↦ (((1 + t n).toNNReal : ℝ) - 1) ^ 2 :=
    hts.congr fun n ↦ by rw [hw, add_sub_cancel_left]
  have hac := infinitePi_gaussianReal_absolutelyContinuous hw0 hds hts'
  have hac' := infinitePi_gaussianReal_absolutelyContinuous' hw0 hds hts'
  obtain ⟨Φ, hΦ, F, hF, hlim⟩ := exists_measurable_ae_tendsto_sum_smul hRe
  have hsq (h : H) : HasSum (fun n ↦ ⟪R h, e n⟫ ^ 2) (‖R h‖ ^ 2) := by
    simpa only [real_inner_comm (R h) (e _), ← sq, real_inner_self_eq_norm_sq] using
      hpars (R h) (R h)
  have hμΦ := infinitePi_map_const_add_eq μ (d := fun _ ↦ 0) (w := fun _ ↦ 1) hF hlim
    (∫ x, x ∂μ) (fun h ↦ by simp [hasSum_zero]) fun h ↦ by
      simpa only [NNReal.coe_one, one_mul, hcoord, hμ] using hsq h
  have hνΦ := infinitePi_map_const_add_eq ν hF (hac.ae_le hlim) (∫ x, x ∂μ)
    (fun h ↦ by
      have h1 : ⟪h, ∫ x, x ∂ν - ∫ x, x ∂μ⟫ = ⟪-d, R h⟫ := by
        rw [← neg_sub, ← hd, inner_neg_right, inner_neg_left, ← adjoint_inner_left, hR,
          real_inner_comm]
      rw [h1]
      simpa only [hcoord, real_inner_comm (e _) (R h)] using hpars (-d) (R h))
    fun h ↦ by
      have h2 : HasSum (fun n ↦ ⟪R h, e n⟫ * ⟪T (e n), R h⟫) ⟪T (R h), R h⟫ := by
        simpa only [adjoint_inner_right] using hpars (R h) (adjoint T (R h))
      rw [hν]
      refine ((hsq h).add h2).congr_fun fun n ↦ ?_
      rw [hw, hcoord, he, real_inner_smul_left, real_inner_comm (R h) (e n)]
      ring
  have hmeas : Measurable fun x ↦ ∫ x, x ∂μ + Φ x := hΦ.const_add _
  have h₁ := hac'.map hmeas
  have h₂ := hac.map hmeas
  rw [hμΦ, hνΦ] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Feldman–Hájek, sufficiency.** Let `R₁` and `R₂` be the square roots of the covariances of the
Gaussian measures `μ` and `ν`. If the range of `R₂` contains the range of `R₁`, the difference of
the means lies in the range of `R₁`, and `R₂ = R₁ S` for a bounded operator `S` such that `S S† - P`
is Hilbert–Schmidt, `P` the orthogonal projection onto `(ker R₁)ᗮ`, then `μ` and `ν` are equivalent.
(The factorization gives the other inclusion of the ranges.) -/
theorem equivalent_of_hilbertSchmidtEnergy_ne_top {μ ν : Measure H} [IsGaussian μ] [IsGaussian ν]
    (hrange : (centeredCovariance μ id).sqrtRange ≤ (centeredCovariance ν id).sqrtRange)
    (hmean : ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange) {S : H →L[ℝ] H}
    (hS : cfc Real.sqrt (centeredCovariance ν id) =
      cfc Real.sqrt (centeredCovariance μ id) ∘L S)
    {ι : Type*} {b : HilbertBasis ι ℝ H}
    (hHS : (S ∘L adjoint S - (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection :
      H →L[ℝ] H).hilbertSchmidtEnergy b ≠ ∞) :
    μ ≪ ν ∧ ν ≪ μ := by
  have hC₁ := isPositive_centeredCovariance μ (id : H → H)
  have hcov (κ : Measure H) [IsGaussian κ] (h : H) :
      covarianceBilin κ h h = ‖cfc Real.sqrt (centeredCovariance κ id) h‖ ^ 2 := by
    rw [(isPositive_centeredCovariance κ id).sq_norm_cfc_sqrt_apply,
      inner_centeredCovariance_eq_covarianceBilin κ aemeasurable_id, Measure.map_id,
      RCLike.re_to_real]
  have hR₁HS : (cfc Real.sqrt (centeredCovariance μ id)).hilbertSchmidtEnergy b ≠ ∞ := by
    rw [hC₁.hilbertSchmidtEnergy_cfc_sqrt, nuclearENorm_centeredCovariance μ aemeasurable_id]
    exact ENNReal.ofReal_ne_top
  obtain ⟨d, hd⟩ := mem_sqrtRange_iff.1 hmean
  rw [sqrtRange_def, sqrtRange_def] at hrange
  set R₁ := cfc Real.sqrt (centeredCovariance μ id)
  set R₂ := cfc Real.sqrt (centeredCovariance ν id)
  have hR₁ : adjoint R₁ = R₁ := IsSelfAdjoint.cfc.adjoint_eq
  have hR₂ : adjoint R₂ = R₂ := IsSelfAdjoint.cfc.adjoint_eq
  set T := S ∘L adjoint S - R₁.kerᗮ.starProjection
  have hT : (T : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.1 ((IsSelfAdjoint.mul_star_self S).sub
      (isSelfAdjoint_starProjection _))
  obtain ⟨e, t, he, ht, hts, hRe, hpars⟩ := exists_eigensequence hT hHS
    (fun x hx ↦ by simpa only [RCLike.re_to_real] using
      re_inner_comp_adjoint_sub_starProjection_add_sq_norm_pos hS hrange hx) hR₁HS
  refine equivalent_of_eigensequence hR₁ he ht hts hRe hpars (hcov μ)
    (fun h ↦ (hcov ν h).trans ?_) hd
  simpa only [hR₁, hR₂, RCLike.re_to_real] using sq_norm_adjoint_apply_of_eq_comp hS h

end ProbabilityTheory.IsGaussian
