/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian measures with proportional covariances: shifts and dilations

Let `μ` and `ν` be Gaussian measures on a separable real Hilbert space whose covariance operators
are proportional, `C_ν = r C_μ` with `r ≠ 0`. Covariance operators are positive, so for `r < 0`
both vanish; let `r > 0`. In the Feldman–Hájek criterion the square roots are
`R` and `√r R`, with the same range, and the factor of `√r R` through `R` with values in
`(ker R)ᗮ` is `√r P`, where `P` is the orthogonal projection onto `(ker R)ᗮ`. The Hilbert–Schmidt
condition asks that `(√r P) (√r P)† - P = (r - 1) P` be Hilbert–Schmidt, which holds exactly when
`r = 1` or the range of `R` is finite-dimensional. So `μ` and `ν` are equivalent exactly when the
difference of their means lies in the range of `R` and one of these two holds.

Two cases of this are classical.

* **Shifts.** The translate of a Gaussian measure by `h` has the same covariance. It is equivalent
  to the measure exactly when `h` lies in the range of `C^{1/2}`, the Cameron–Martin space, and
  mutually singular to it otherwise.
* **Dilations.** The image of a Gaussian measure under `x ↦ c x` has covariance `c² C`. If the range
  of `C^{1/2}` is infinite-dimensional, the two measures are mutually singular unless `c = ±1`,
  whatever the mean is, and for a centred measure they are equivalent when `c = ±1`.

## Main results

* `ProbabilityTheory.IsGaussian.equivalent_iff_of_centeredCovariance_eq_smul`: the criterion for
  proportional covariances.
* `ProbabilityTheory.IsGaussian.equivalent_map_add_iff`: shifts.
* `MeasureTheory.Measure.mutuallySingular_map_smul`: dilations by `c ≠ ±1`, without centring.
* `ProbabilityTheory.IsGaussian.equivalent_map_smul_iff`: dilations of a centred measure.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13 and the remark after it, p. 531.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Definition 2.50 and Proposition 2.52, p. 28.
-/

public section

open MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal

namespace ProbabilityTheory.IsGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- The criterion for proportional covariances `C_ν = r C_μ`, for `r > 0`. -/
private theorem equivalent_iff_of_centeredCovariance_eq_smul_of_pos {μ ν : Measure H}
    [IsGaussian μ] [IsGaussian ν] {r : ℝ} (hr : 0 < r)
    (hC : centeredCovariance ν id = r • centeredCovariance μ id) :
    (μ ≪ ν ∧ ν ≪ μ) ↔ ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ∧
      (r = 1 ∨ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  set C := centeredCovariance μ id
  set R := cfc Real.sqrt C
  set P := R.kerᗮ.starProjection
  -- The square root of `C_ν` is `√r R = R (√r P)`, and `√r P` takes values in `(ker R)ᗮ`.
  have hsqrt : cfc Real.sqrt (centeredCovariance ν id) = √r • R := by
    rw [hC, cfc_sqrt_smul hr.le]
  have hfactor : cfc Real.sqrt (centeredCovariance ν id) = R ∘L (√r • P) := by
    rw [hsqrt, comp_smul, comp_starProjection_orthogonal_ker]
  have hSK (x : H) : (√r • P) x ∈ R.kerᗮ :=
    R.kerᗮ.smul_mem _ (R.kerᗮ.starProjection_apply_mem x)
  -- The Hilbert–Schmidt operator of the criterion is `(r - 1) P`.
  have hPP : P ∘L P = P := by
    rw [← mul_def]
    exact R.kerᗮ.isIdempotentElem_starProjection.eq
  have hT : (√r • P) ∘L adjoint (√r • P) - P = (r - 1) • P := by
    rw [map_smulₛₗ, (isSelfAdjoint_starProjection _).adjoint_eq, smul_comp, comp_smul, hPP]
    simp [smul_smul, Real.mul_self_sqrt hr.le, sub_smul]
  have hHS : ((r - 1) • P).hilbertSchmidtEnergy b ≠ ∞ ↔
      r = 1 ∨ FiniteDimensional ℝ C.sqrtRange := by
    rw [C.finiteDimensional_sqrtRange_iff, ← hilbertSchmidtEnergy_starProjection_ne_top_iff _ b,
      hilbertSchmidtEnergy_smul, ne_eq, ENNReal.mul_eq_top]
    simp [sub_eq_zero, or_iff_not_imp_left, P, R]
  rw [equivalent_iff_feldmanHajek μ ν b, hC, C.sqrtRange_smul hr, ← hC, eq_self, true_and]
  refine and_congr_right fun _ ↦ ⟨fun ⟨S, hS, hSK', hS2⟩ ↦ ?_, fun h ↦ ⟨_, hfactor, hSK, ?_⟩⟩
  · obtain rfl := eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker (hS.symm.trans hfactor) hSK' hSK
    rwa [hT, hHS] at hS2
  · rwa [hT, hHS]

/-- **Gaussian measures with proportional covariances.** Let `μ` and `ν` be Gaussian measures on a
separable real Hilbert space whose covariance operators satisfy `C_ν = r C_μ` with `r ≠ 0`. They
are equivalent exactly when the difference of their means lies in the range of `C_μ^{1/2}`, and
either `r = 1` or that range is finite-dimensional. For `r < 0` both covariances vanish, since they
are positive operators. -/
theorem equivalent_iff_of_centeredCovariance_eq_smul {μ ν : Measure H} [IsGaussian μ]
    [IsGaussian ν] {r : ℝ} (hr : r ≠ 0)
    (hC : centeredCovariance ν id = r • centeredCovariance μ id) :
    (μ ≪ ν ∧ ν ≪ μ) ↔ ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ∧
      (r = 1 ∨ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) := by
  rcases hr.lt_or_gt with hr | hr
  · -- The quadratic forms `⟪C_μ x, x⟫ ≥ 0` and `⟪C_ν x, x⟫ = r ⟪C_μ x, x⟫ ≥ 0` vanish.
    have hμ := isPositive_centeredCovariance μ id
    have hC₀ : centeredCovariance μ id = 0 := by
      refine coe_injective (hμ.isSymmetric.inner_map_self_eq_zero.1
        fun x ↦ le_antisymm ?_ (hμ.inner_nonneg_left x))
      have h := (isPositive_centeredCovariance ν id).inner_nonneg_left x
      rw [hC, smul_apply, real_inner_smul_left] at h
      exact nonpos_of_mul_nonneg_right h hr
    rw [equivalent_iff_of_centeredCovariance_eq_smul_of_pos one_pos (by rw [hC, hC₀, smul_zero,
      smul_zero]), hC₀]
    have hfin : FiniteDimensional ℝ (0 : H →L[ℝ] H).sqrtRange := by
      rw [sqrtRange_zero]
      infer_instance
    simp only [hfin, or_true]
  · exact equivalent_iff_of_centeredCovariance_eq_smul_of_pos hr hC

/-- **Shifts of a Gaussian measure.** The translate of a Gaussian measure `μ` on a separable real
Hilbert space by `h` is equivalent to `μ` exactly when `h` lies in the range of `C^{1/2}`, the
Cameron–Martin space of `μ`, and mutually singular to `μ` otherwise. -/
theorem equivalent_map_add_iff (μ : Measure H) [IsGaussian μ] (h : H) :
    ((μ.map (· + h) ≪ μ ∧ μ ≪ μ.map (· + h)) ↔ h ∈ (centeredCovariance μ id).sqrtRange) ∧
      (h ∉ (centeredCovariance μ id).sqrtRange → μ.map (· + h) ⟂ₘ μ) := by
  have hmeas : Measurable (· + h : H → H) := measurable_add_const h
  have hC : centeredCovariance (μ.map (· + h)) id = centeredCovariance μ id := by
    rw [centeredCovariance_map μ aemeasurable_id hmeas.aemeasurable]
    exact centeredCovariance_add_const μ id h
  have hmean : ∫ x, x ∂(μ.map (· + h)) - ∫ x, x ∂μ = h := by
    rw [integral_map (f := fun x ↦ x) hmeas.aemeasurable aestronglyMeasurable_id,
      integral_add (f := fun x ↦ x) IsGaussian.integrable_id (integrable_const h),
      integral_const, probReal_univ, one_smul, add_sub_cancel_left]
  have key : (μ.map (· + h) ≪ μ ∧ μ ≪ μ.map (· + h)) ↔
      h ∈ (centeredCovariance μ id).sqrtRange := by
    rw [equivalent_iff_of_centeredCovariance_eq_smul one_ne_zero
      (hC.symm.trans (one_smul ℝ _).symm),
      hmean, hC]
    simp
  exact ⟨key, fun hh ↦ (equivalent_or_mutuallySingular _ μ).resolve_left fun he ↦ hh (key.1 he)⟩

/-- If the range of `C^{1/2}` is infinite-dimensional, a Gaussian measure is equivalent to its image
under `x ↦ c x` only when `c² = 1`. The measure need not be centred. -/
private theorem sq_eq_one_of_equivalent_map_smul (μ : Measure H) [IsGaussian μ]
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) {c : ℝ}
    (h : μ.map (c • ·) ≪ μ ∧ μ ≪ μ.map (c • ·)) : c ^ 2 = 1 := by
  have : IsGaussian (μ.map (c • ·)) := TauCeti.Probability.isGaussian_map_smul c
  have hC : centeredCovariance (μ.map (c • ·)) id = c ^ 2 • centeredCovariance μ id := by
    rw [centeredCovariance_map μ aemeasurable_id (measurable_const_smul c).aemeasurable]
    exact centeredCovariance_const_smul μ aemeasurable_id c
  rw [and_comm] at h
  rcases eq_or_ne c 0 with rfl | hc
  · -- The image is a point mass, with covariance `0`, so the ranges of the square roots differ.
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
    rw [equivalent_iff_feldmanHajek μ _ b, hC, zero_pow two_ne_zero, zero_smul,
      sqrtRange_zero] at h
    exact (hdim (h.1 ▸ inferInstance)).elim
  · rw [equivalent_iff_of_centeredCovariance_eq_smul (pow_ne_zero 2 hc) hC] at h
    exact h.2.resolve_right hdim

/-- **Dilations of a Gaussian measure.** A Gaussian measure on a separable real Hilbert space whose
range of `C^{1/2}` is infinite-dimensional is mutually singular to its image under `x ↦ c x` for
every `c ≠ ±1`. The measure need not be centred. -/
theorem _root_.MeasureTheory.Measure.mutuallySingular_map_smul (μ : Measure H) [IsGaussian μ]
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) {c : ℝ} (hc₁ : c ≠ 1)
    (hc₂ : c ≠ -1) : μ.map (c • ·) ⟂ₘ μ :=
  have : IsGaussian (μ.map (c • ·)) := TauCeti.Probability.isGaussian_map_smul c
  (equivalent_or_mutuallySingular _ μ).resolve_left fun h ↦
    (sq_eq_one_iff.1 (sq_eq_one_of_equivalent_map_smul μ hdim h)).elim hc₁ hc₂

/-- **Dilations of a centred Gaussian measure.** Let `μ` be a centred Gaussian measure on a
separable real Hilbert space whose range of `C^{1/2}` is infinite-dimensional. Its image under
`x ↦ c x` is equivalent to `μ` exactly when `c = 1` or `c = -1`, and mutually singular to `μ`
otherwise. The singularity holds without centring,
`MeasureTheory.Measure.mutuallySingular_map_smul`. -/
theorem equivalent_map_smul_iff (μ : Measure H) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) (c : ℝ) :
    ((μ.map (c • ·) ≪ μ ∧ μ ≪ μ.map (c • ·)) ↔ c = 1 ∨ c = -1) ∧
      (c ≠ 1 → c ≠ -1 → μ.map (c • ·) ⟂ₘ μ) := by
  refine ⟨⟨fun h ↦ sq_eq_one_iff.1 (sq_eq_one_of_equivalent_map_smul μ hdim h), ?_⟩,
    μ.mutuallySingular_map_smul hdim⟩
  rintro (rfl | rfl)
  · simp [Measure.AbsolutelyContinuous.rfl]
  · simp [map_neg_eq_self μ hμ, Measure.AbsolutelyContinuous.rfl]

end ProbabilityTheory.IsGaussian
