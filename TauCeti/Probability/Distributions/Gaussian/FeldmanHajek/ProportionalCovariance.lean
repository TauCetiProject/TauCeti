/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Projection
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian measures with proportional covariances: shifts and dilations

Let `μ` and `ν` be Gaussian measures on a separable real Hilbert space whose covariance operators
are proportional, `C_ν = a C_μ` with `a > 0`. The Feldman–Hájek criterion then reads: `μ` and `ν`
are equivalent exactly when the difference of their means lies in the range of `C_μ^{1/2}` and
either `a = 1` or that range is finite-dimensional. Indeed, with `R = C_μ^{1/2}` and `P` the
orthogonal projection onto `(ker R)ᗮ`, the square root of `C_ν` is `√a R = R (√a P)`, so the
operator of the criterion is `S = √a P` and `S S† - P = (a - 1) P`, which is Hilbert–Schmidt
exactly when `a = 1` or `P` has finite rank.

Two cases are the classical consequences of the Feldman–Hájek theorem.

* **Shifts.** The translate of a Gaussian measure by `h` has the same covariance, so it is
  equivalent to the measure exactly when `h` lies in the range of `C^{1/2}`, the Cameron–Martin
  space, and mutually singular to it otherwise.
* **Dilations.** The image of a Gaussian measure under `x ↦ c x` has covariance `c² C`.
  When the range of `C^{1/2}` is infinite-dimensional, the two measures are mutually singular
  unless `c = ±1`, and for a centred measure they are equivalent when `c = ±1`.

## Main results

* `MeasureTheory.Measure.equivalent_iff_of_centeredCovariance_eq_smul`: the criterion for
  proportional covariances.
* `MeasureTheory.Measure.equivalent_map_add_iff`,
  `MeasureTheory.Measure.mutuallySingular_map_add`: shifts.
* `MeasureTheory.Measure.equivalent_map_smul_iff`,
  `MeasureTheory.Measure.mutuallySingular_map_smul`: dilations.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13 and the remark after it, p. 531.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Definition 2.50 and Proposition 2.52, p. 28.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti ContinuousLinearMap
open scoped ENNReal

namespace MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Gaussian measures with proportional covariances.** Let `μ` and `ν` be Gaussian measures on
a separable real Hilbert space whose covariance operators satisfy `C_ν = a C_μ` with `a > 0`. They
are equivalent exactly when the difference of their means lies in the range of `C_μ^{1/2}` and
either `a = 1` or that range is finite-dimensional. -/
theorem equivalent_iff_of_centeredCovariance_eq_smul (μ ν : Measure H) [IsGaussian μ]
    [IsGaussian ν] {a : ℝ} (ha : 0 < a)
    (hcov : centeredCovariance ν id = a • centeredCovariance μ id) :
    (μ ≪ ν ∧ ν ≪ μ) ↔ ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ∧
      (a = 1 ∨ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) := by
  set C := centeredCovariance μ id
  set R := cfc Real.sqrt C
  set P := R.kerᗮ.starProjection
  have hC : C.IsPositive := isPositive_centeredCovariance μ id
  have hRP : R ∘L P = R := R.comp_starProjection_orthogonal_ker
  have hPker (x : H) : P x ∈ R.kerᗮ := Submodule.starProjection_apply_mem _ x
  -- The factor of the criterion is `√a P`, and it is the only one.
  have hSa : √a • R = R ∘L (√a • P) := by rw [ContinuousLinearMap.comp_smul, hRP]
  have hSaker (x : H) : (√a • P) x ∈ R.kerᗮ := Submodule.smul_mem _ _ (hPker x)
  have hS (S : H →L[ℝ] H) (hS : √a • R = R ∘L S) (hSker : ∀ x, S x ∈ R.kerᗮ) :
      S ∘L adjoint S - P = (a - 1) • P := by
    have hPP : P ∘L adjoint P = P :=
      isStarProjection_iff_mul_star_self_eq_self.mp isStarProjection_starProjection
    rw [eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker (hS.symm.trans hSa) hSker hSaker]
    simp [smul_comp, hPP, smul_smul, sub_smul, Real.mul_self_sqrt ha.le]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hHS : ((a - 1) • P).hilbertSchmidtEnergy b ≠ ∞ ↔
      a = 1 ∨ P.hilbertSchmidtEnergy b ≠ ∞ := by
    rw [hilbertSchmidtEnergy_smul, ne_eq, ENNReal.mul_eq_top]
    simp [sub_eq_zero, or_iff_not_imp_left]
  rw [IsGaussian.equivalent_iff_feldmanHajek μ ν b, hcov, C.sqrtRange_smul hC.isSelfAdjoint ha,
    C.cfc_sqrt_smul hC.isSelfAdjoint ha.le,
    C.finiteDimensional_sqrtRange_iff, ← R.kerᗮ.hilbertSchmidtEnergy_starProjection_ne_top_iff b]
  constructor
  · rintro ⟨-, hm, S, hSR, hSker, hSHS⟩
    exact ⟨hm, hHS.1 (hS S hSR hSker ▸ hSHS)⟩
  · rintro ⟨hm, h⟩
    exact ⟨rfl, hm, √a • P, hSa, hSaker, hS _ hSa hSaker ▸ hHS.2 h⟩

/-- **Shifts of a Gaussian measure.** The translate of a Gaussian measure on a separable real
Hilbert space by `h` is equivalent to it exactly when `h` lies in the range of `C^{1/2}`, the
Cameron–Martin space. Otherwise the two are mutually singular, `mutuallySingular_map_add`. -/
theorem equivalent_map_add_iff (μ : Measure H) [IsGaussian μ] (h : H) :
    (μ.map (· + h) ≪ μ ∧ μ ≪ μ.map (· + h)) ↔ h ∈ (centeredCovariance μ id).sqrtRange := by
  have hcov : centeredCovariance (μ.map (· + h)) id = (1 : ℝ) • centeredCovariance μ id := by
    rw [one_smul, μ.centeredCovariance_id_map (by fun_prop)]
    exact centeredCovariance_add_const μ id h
  have hmean : ∫ x, x ∂(μ.map (· + h)) = ∫ x, x ∂μ + h := by
    rw [integral_map (f := fun x ↦ x) (by fun_prop) aestronglyMeasurable_id,
      integral_add (f := fun x ↦ x) IsGaussian.integrable_id (integrable_const h)]
    simp
  rw [and_comm, μ.equivalent_iff_of_centeredCovariance_eq_smul _ one_pos hcov, hmean,
    sub_add_cancel_left, neg_mem_iff]
  simp

/-- **Shifts of a Gaussian measure.** The translate of a Gaussian measure on a separable real
Hilbert space by an `h` outside the range of `C^{1/2}` is mutually singular to it. -/
theorem mutuallySingular_map_add (μ : Measure H) [IsGaussian μ] {h : H}
    (hh : h ∉ (centeredCovariance μ id).sqrtRange) : μ.map (· + h) ⟂ₘ μ :=
  (IsGaussian.equivalent_or_mutuallySingular _ _).resolve_left
    (mt (μ.equivalent_map_add_iff h).1 hh)

/-- Equivalence to a dilate forces the dilation factor to square to `1` once the range of
`C^{1/2}` is infinite-dimensional, without any centring assumption. -/
private theorem sq_eq_one_of_equivalent_map_smul (μ : Measure H) [IsGaussian μ]
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) {c : ℝ}
    (h : μ ≪ μ.map (c • ·) ∧ μ.map (c • ·) ≪ μ) : c ^ 2 = 1 := by
  have : IsGaussian (μ.map (c • ·)) := TauCeti.Probability.isGaussian_map_smul c
  have hcov : centeredCovariance (μ.map (c • ·)) id = c ^ 2 • centeredCovariance μ id :=
    (μ.centeredCovariance_id_map (by fun_prop)).trans
      (centeredCovariance_const_smul μ aemeasurable_id c)
  rcases eq_or_ne c 0 with rfl | hc
  · -- The image is the point mass at `0`, whose covariance has square root `0`.
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
    rw [IsGaussian.equivalent_iff_feldmanHajek μ _ b, hcov, zero_pow two_ne_zero, zero_smul,
      sqrtRange_zero] at h
    exact (hdim (h.1 ▸ inferInstance)).elim
  rw [μ.equivalent_iff_of_centeredCovariance_eq_smul _ (by positivity) hcov] at h
  exact h.2.resolve_right hdim

/-- **Dilations of a Gaussian measure.** A centred Gaussian measure on a separable real Hilbert
space whose range of `C^{1/2}` is infinite-dimensional is equivalent to its image under `x ↦ c x`
exactly when `c = ±1`. Otherwise the two are mutually singular, `mutuallySingular_map_smul`. -/
theorem equivalent_map_smul_iff (μ : Measure H) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) (c : ℝ) :
    (μ.map (c • ·) ≪ μ ∧ μ ≪ μ.map (c • ·)) ↔ c = 1 ∨ c = -1 := by
  rw [← sq_eq_one_iff]
  refine ⟨fun h ↦ μ.sq_eq_one_of_equivalent_map_smul hdim h.symm, fun hc ↦ ?_⟩
  have : IsGaussian (μ.map (c • ·)) := TauCeti.Probability.isGaussian_map_smul c
  have hcov : centeredCovariance (μ.map (c • ·)) id = (1 : ℝ) • centeredCovariance μ id := by
    rw [← hc, μ.centeredCovariance_id_map (by fun_prop)]
    exact centeredCovariance_const_smul μ aemeasurable_id c
  rw [and_comm, μ.equivalent_iff_of_centeredCovariance_eq_smul _ one_pos hcov,
    integral_map (f := fun x ↦ x) (by fun_prop) aestronglyMeasurable_id, integral_smul, hμ]
  simp

/-- **Dilations of a Gaussian measure.** A Gaussian measure on a separable real Hilbert space
whose range of `C^{1/2}` is infinite-dimensional is mutually singular to its image under
`x ↦ c x` for every `c ≠ ±1`. No centring is needed. -/
theorem mutuallySingular_map_smul (μ : Measure H) [IsGaussian μ]
    (hdim : ¬ FiniteDimensional ℝ (centeredCovariance μ id).sqrtRange) {c : ℝ} (hc₁ : c ≠ 1)
    (hc₂ : c ≠ -1) : μ.map (c • ·) ⟂ₘ μ :=
  have : IsGaussian (μ.map (c • ·)) := TauCeti.Probability.isGaussian_map_smul c
  (IsGaussian.equivalent_or_mutuallySingular _ _).resolve_left fun h ↦
    not_or.2 ⟨hc₁, hc₂⟩ (sq_eq_one_iff.1 (μ.sq_eq_one_of_equivalent_map_smul hdim h.symm))

end MeasureTheory.Measure
