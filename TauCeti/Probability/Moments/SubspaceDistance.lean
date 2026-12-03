/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Trace
public import TauCeti.Probability.Moments.HansonWright
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.StarProjection
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments

/-!
# Concentration of distances to subspaces

For independent centered variance-one sub-Gaussian coordinates, squared distance to a subspace
has mean equal to its codimension. The Hanson–Wright inequality gives concentration of this
squared distance and, consequently, concentration of the distance around the square root of
codimension. The estimates also apply to independent random subspaces with varying codimension;
measurability and independence are imposed on their orthogonal-complement projections.
For complex coordinates that are sub-Gaussian in every real direction, the complex
Hanson–Wright inequality gives concentration of the squared distance of the same form, with a
larger absolute constant, and a lower tail for the distance that is exponentially small in any
lower bound on the codimension. The real and imaginary parts of a coordinate may then be
dependent. Two-sided concentration of the distance itself around the square root of codimension
is stated only for real coordinates.

These estimates supply distance bounds in invertibility arguments for random matrices.

## Main results

* `Submodule.integral_infDist_sq_eq_finrank_orthogonal`: the mean squared distance.
* `ProbabilityTheory.iIndepFun.measureReal_abs_infDist_sub_sqrt_finrank_orthogonal_gt_le`:
  concentration around the square root of codimension for a fixed subspace.
* `ProbabilityTheory.iIndepFun.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun`: the
  lower-tail bound under lower bounds on codimension and coordinate second moments.
* `ProbabilityTheory.iIndepFun.measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_complex`
  and `ProbabilityTheory.iIndepFun.measureReal_infDist_sq_lt_finrank_orthogonal_sub_le_complex`:
  concentration and the lower tail of the squared distance for complex coordinates.
* `ProbabilityTheory.iIndepFun.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun_complex`:
  the lower-tail bound for the distance under a lower bound on codimension, for complex
  coordinates.
* `ProbabilityTheory.measureReal_pi_infDist_sub_const_lt_le`: the same lower tail for a vector
  with i.i.d. complex coordinates whose deviations from their mean are bounded and have second
  moment at least `σ ^ 2`, at the scale `σ √d` for `d` at most the codimension.

## References

* R. Vershynin, *High-Dimensional Probability*, 2018, Theorem 6.3.2 and Exercise 6.3.4.
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, 2008, §4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Submodule

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- For square-integrable coordinates with orthogonal mixed second moments and unit second
moments, the integral of squared distance to a subspace is its codimension over the real or
complex scalar field. Neither centering nor independence nor finiteness of the measure is needed. -/
theorem integral_infDist_sq_eq_finrank_orthogonal {𝕜 : Type*} [RCLike 𝕜]
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) {X : ι → Ω → 𝕜}
    (hX : ∀ i, MemLp (X i) 2 P)
    (horth : Pairwise fun i j ↦ ∫ ω, star (X i ω) * X j ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = 1) :
    ∫ ω, Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) ^ 2 ∂P =
      (Module.finrank 𝕜 Uᗮ : ℝ) := by
  classical
  let A := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm Uᗮ.starProjection
  have hquad (ω : Ω) : RCLike.re (star (fun i ↦ X i ω) ⬝ᵥ A *ᵥ (fun i ↦ X i ω)) =
      Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) ^ 2 := by
    simp [A, U.star_dotProduct_toEuclideanCLM_symm_starProjection_orthogonal]
  obtain ⟨hint, hmean⟩ :=
    TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_integral_eq_zero
      (fun i ↦ (hX i).norm.integrable_sq)
      (fun i j _ ↦ (hX i).star.integrable_mul (hX j)) horth A
  have htrace : ∫ ω, star (fun i ↦ X i ω) ⬝ᵥ A *ᵥ (fun i ↦ X i ω) ∂P = A.trace := by
    simpa only [hvar, RCLike.ofReal_one, mul_one, Matrix.trace, Matrix.diag] using hmean
  rw [← integral_congr_ae (.of_forall hquad), integral_re hint, htrace,
    Uᗮ.trace_toEuclideanCLM_symm_starProjection, RCLike.natCast_re]

end Submodule

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ}

/-- Squared distance to an independent random subspace of codimension at most `d` satisfies the
Hanson–Wright bound. The coordinate variance proxy is `K`, rather than `K ^ 2` as in the
sub-Gaussian norm convention. -/
theorem measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_of_indepFun
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUX : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ X i ω) P)
    {d : ℕ} (hd : ∀ᵐ ω ∂P, Module.finrank ℝ (U ω)ᗮ ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) ^ 2 -
        Module.finrank ℝ (U ω)ᗮ|} ≤
      2 * exp (-(1 / 3200) * min (t ^ 2 / ((K : ℝ) ^ 2 * d)) (t / K)) := by
  classical
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let A (ω : Ω) := e.symm ((U ω)ᗮ.starProjection)
  have he : Measurable e.symm :=
    Matrix.continuous_toEuclideanCLM_symm.measurable
  have hA : AEMeasurable A P := he.comp_aemeasurable hU
  have hAX : IndepFun A (fun ω i ↦ X i ω) P := hUX.comp he measurable_id
  have hF : ∀ᵐ ω ∂P, ∑ i, ∑ j, A ω i j ^ 2 ≤ (d : ℝ) := by
    filter_upwards [hd] with ω hω
    calc
      ∑ i, ∑ j, A ω i j ^ 2 = (Module.finrank ℝ (U ω)ᗮ : ℝ) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (U ω)ᗮ.sum_norm_sq_toEuclideanCLM_symm_starProjection
      _ ≤ d := by exact_mod_cast hω
  have hop : ∀ᵐ ω ∂P, ‖A ω‖ ≤ 1 := .of_forall fun ω ↦
    (U ω)ᗮ.l2_opNorm_toEuclideanCLM_symm_starProjection_le
  have hquad (ω : Ω) : (fun i ↦ X i ω) ⬝ᵥ A ω *ᵥ (fun i ↦ X i ω) =
      Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) ^ 2 := by
    simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      (U ω).star_dotProduct_toEuclideanCLM_symm_starProjection_orthogonal (fun i ↦ X i ω)
  have htr (ω : Ω) : ∑ i, A ω i i * ∫ ω', X i ω' ^ 2 ∂P =
      (Module.finrank ℝ (U ω)ᗮ : ℝ) := by
    simpa only [hvar, mul_one, Matrix.trace, Matrix.diag] using
      (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection
  have hbound := hindep.measureReal_abs_dotProduct_mulVec_sub_sum_diag_gt_le_of_ae_bound
    hX hA hAX hF hop ht
  simp only [mul_one] at hbound
  simpa only [hquad, htr] using hbound

/-- Squared distance to a fixed subspace concentrates around its codimension. -/
theorem measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) ^ 2 -
        Module.finrank ℝ Uᗮ|} ≤
      2 * exp (-(1 / 3200) * min (t ^ 2 / ((K : ℝ) ^ 2 * Module.finrank ℝ Uᗮ)) (t / K)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_of_indepFun
    hX hvar (fun _ ↦ U)
    aemeasurable_const (indepFun_const_left _ _) (.of_forall fun _ ↦ le_rfl) ht

-- Relate the distance event to the particular normalization used in its concentration proof.
private lemma distance_deviation_subset [DecidableEq ι]
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 < t) :
    let A (ω : Ω) := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (U ω)ᗮ.starProjection
    let s (M : Matrix ι ι ℝ) := max (√M.trace * t) (t ^ 2)
    let B (ω : Ω) := (s (A ω))⁻¹ • A ω
    {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) -
        √(Module.finrank ℝ (U ω)ᗮ : ℝ)|} ⊆
      {ω | 1 < |(fun i ↦ X i ω) ⬝ᵥ B ω *ᵥ (fun i ↦ X i ω) -
        ∑ i, B ω i i * ∫ ω', X i ω' ^ 2 ∂P|} := by
  intro A s B
  have hs (M : Matrix ι ι ℝ) : 0 < s M := (sq_pos_of_pos ht).trans_le (le_max_right _ _)
  have htr (ω : Ω) : (A ω).trace = (Module.finrank ℝ (U ω)ᗮ : ℝ) :=
    (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection
  intro ω hω
  have hquad : (fun i ↦ X i ω) ⬝ᵥ A ω *ᵥ (fun i ↦ X i ω) =
      Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) ^ 2 := by
    simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      (U ω).star_dotProduct_toEuclideanCLM_symm_starProjection_orthogonal (fun i ↦ X i ω)
  have hdiag : ∑ i, A ω i i = (A ω).trace := by simp only [Matrix.trace, Matrix.diag]
  simp only [Set.mem_ofPred_eq, B, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.smul_apply, smul_eq_mul, hvar, mul_one, ← Finset.mul_sum, hdiag,
    hquad, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hs _))]
  rw [inv_mul_eq_div, lt_div_iff₀ (hs _), one_mul]
  let a := Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _)
  have ha : 0 ≤ a := Metric.infDist_nonneg
  have hω' : t < |a - √(A ω).trace| := by simpa only [Set.mem_ofPred_eq, htr, a] using hω
  exact Real.max_sqrt_mul_sq_lt_abs_sq_sub ha ht.le hω'

-- Normalize the projection at both squared-distance thresholds; its mean is unrestricted.
private theorem normalized_projection_deviation_le [DecidableEq ι]
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hK : 1 ≤ (K : ℝ))
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUX : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ X i ω) P)
    {t : ℝ} (ht : 0 < t) :
    let A (ω : Ω) := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (U ω)ᗮ.starProjection
    let s (M : Matrix ι ι ℝ) := max (√M.trace * t) (t ^ 2)
    let B (ω : Ω) := (s (A ω))⁻¹ • A ω
    P.real {ω | 1 < |(fun i ↦ X i ω) ⬝ᵥ B ω *ᵥ (fun i ↦ X i ω) -
        ∑ i, B ω i i * ∫ ω', X i ω' ^ 2 ∂P|} ≤
      2 * exp (-t ^ 2 / (3200 * (K : ℝ) ^ 2)) := by
  intro A s B
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have he : Measurable e.symm :=
    Matrix.continuous_toEuclideanCLM_symm.measurable
  have hA : AEMeasurable A P := he.comp_aemeasurable hU
  have hAX : IndepFun A (fun ω i ↦ X i ω) P := hUX.comp he measurable_id
  have htr (ω : Ω) : (A ω).trace = (Module.finrank ℝ (U ω)ᗮ : ℝ) :=
    (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection
  -- Normalize at the larger squared-distance threshold in the two Bernstein regimes.
  have hs (M : Matrix ι ι ℝ) : 0 < s M := (sq_pos_of_pos ht).trans_le (le_max_right _ _)
  have hnorm : Measurable (fun M : Matrix ι ι ℝ ↦ (s M)⁻¹ • M) := by dsimp [s]; fun_prop
  have hB : AEMeasurable B P := hnorm.comp_aemeasurable hA
  have hBX : IndepFun B (fun ω i ↦ X i ω) P := hAX.comp hnorm measurable_id
  have hF : ∀ᵐ ω ∂P, ∑ i, ∑ j, B ω i j ^ 2 ≤ (t ^ 2)⁻¹ := .of_forall fun ω ↦ by
    have hr : 0 ≤ (A ω).trace := by rw [htr]; positivity
    have hsum : ∑ i, ∑ j, A ω i j ^ 2 = (A ω).trace := by
      rw [htr]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (U ω)ᗮ.sum_norm_sq_toEuclideanCLM_symm_starProjection
    have hst : (A ω).trace * t ^ 2 ≤ s (A ω) ^ 2 := by
      have hh := (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) ht.le) (hs _).le).2
        (le_max_left (√(A ω).trace * t) (t ^ 2))
      nlinarith [sq_sqrt hr]
    simp only [B, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsum]
    rw [inv_pow, inv_mul_eq_div, ← one_div (t ^ 2)]
    exact (div_le_div_iff₀ (sq_pos_of_pos (hs _)) (sq_pos_of_pos ht)).2 (by simpa using hst)
  have hop : ∀ᵐ ω ∂P, ‖B ω‖ ≤ (t ^ 2)⁻¹ := .of_forall fun ω ↦ by
    have hAn : ‖A ω‖ ≤ 1 := (U ω)ᗮ.l2_opNorm_toEuclideanCLM_symm_starProjection_le
    simp only [B, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs _))]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (hs _).le) hAn).trans
      (inv_anti₀ (sq_pos_of_pos ht) (le_max_right _ _))
  have hbound := hindep.measureReal_abs_dotProduct_mulVec_sub_sum_diag_gt_le_of_ae_inv_bound
    hX hB hBX hF hop (by norm_num : (0 : ℝ) ≤ 1) hK
  simpa only [one_pow, one_mul] using hbound

/-- Distance to an independent random subspace concentrates around the square root of its
codimension, which may vary with the subspace. The bound uses the coordinate variance proxy `K`. -/
theorem measureReal_abs_infDist_sub_sqrt_finrank_orthogonal_gt_le_of_indepFun
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUX : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ X i ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) -
        √(Module.finrank ℝ (U ω)ᗮ : ℝ)|} ≤
      2 * exp (-t ^ 2 / (3200 * (K : ℝ) ^ 2)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht
  · simp only [sq, zero_mul, neg_zero, zero_div, exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  by_cases hK : 1 ≤ (K : ℝ)
  · exact (measureReal_mono (distance_deviation_subset hvar U ht)).trans
      (normalized_projection_deviation_le hindep hX hK U hU hUX ht)
  have : IsEmpty ι := ⟨fun i ↦ hK (by simpa only [hvar i] using (hX i).integral_sq_le)⟩
  have hzero (ω : Ω) : Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) = 0 := by
    apply Metric.infDist_zero_of_mem
    rw [Subsingleton.elim (WithLp.toLp 2 (fun i ↦ X i ω)) 0]
    exact (U ω).zero_mem
  have hempty : {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) -
      √(Module.finrank ℝ (U ω)ᗮ : ℝ)|} = ∅ := by
    ext ω
    simp [hzero, Module.finrank_zero_of_subsingleton, not_lt.mpr ht.le]
  rw [hempty, measureReal_empty]
  positivity

/-- Distance to a fixed subspace has a dimension-free sub-Gaussian deviation bound around the
square root of its codimension. -/
theorem measureReal_abs_infDist_sub_sqrt_finrank_orthogonal_gt_le
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) -
        √(Module.finrank ℝ Uᗮ : ℝ)|} ≤
      2 * exp (-t ^ 2 / (3200 * (K : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_abs_infDist_sub_sqrt_finrank_orthogonal_gt_le_of_indepFun
    hX hvar (fun _ ↦ U)
    aemeasurable_const (indepFun_const_left _ _) ht

-- Lower second moments make the unnormalized mean dominate the projection trace.
private lemma additive_lower_tail_subset [DecidableEq ι]
    (hvar : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 < t) :
    let A (ω : Ω) := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (U ω)ᗮ.starProjection
    let s (M : Matrix ι ι ℝ) := max (√M.trace * t) (t ^ 2)
    let B (ω : Ω) := (s (A ω))⁻¹ • A ω
    {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
        √(Module.finrank ℝ (U ω)ᗮ : ℝ) - t} ⊆
      {ω | 1 < |(fun i ↦ X i ω) ⬝ᵥ B ω *ᵥ (fun i ↦ X i ω) -
        ∑ i, B ω i i * ∫ ω', X i ω' ^ 2 ∂P|} := by
  intro A s B ω hdist
  simp only [Set.mem_ofPred_eq] at hdist
  have hs : 0 < s (A ω) := (sq_pos_of_pos ht).trans_le (le_max_right _ _)
  have htr : (A ω).trace = (Module.finrank ℝ (U ω)ᗮ : ℝ) :=
    (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection
  have hp : IsStarProjection (A ω) :=
    isStarProjection_starProjection.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
  have hm : (A ω).trace ≤ ∑ i, A ω i i * ∫ ω', X i ω' ^ 2 ∂P :=
    Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hp.diag_nonneg i) (hvar i)
  have hquad : (fun i ↦ X i ω) ⬝ᵥ A ω *ᵥ (fun i ↦ X i ω) =
      Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) ^ 2 := by
    simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      (U ω).star_dotProduct_toEuclideanCLM_symm_starProjection_orthogonal (fun i ↦ X i ω)
  have hdev : t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) -
      √(A ω).trace| := by
    rw [htr, abs_of_neg (by linarith)]
    linarith
  have hlt := Real.max_sqrt_mul_sq_lt_abs_sq_sub Metric.infDist_nonneg ht.le hdev
  have hsq : Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) ^ 2 <
      (A ω).trace := by
    have hroot : Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
        √(A ω).trace := by rw [htr]; linarith
    nlinarith [sq_sqrt (by rw [htr]; positivity : 0 ≤ (A ω).trace),
      Metric.infDist_nonneg (x := WithLp.toLp 2 (fun i ↦ X i ω)) (s := (U ω : Set _))]
  rw [abs_of_neg (sub_neg.mpr hsq)] at hlt
  simp only [Set.mem_ofPred_eq, B, Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, hquad, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hs)]
  rw [inv_mul_eq_div, lt_div_iff₀ hs, one_mul]
  exact lt_abs.mpr (.inr (by linarith))

/-- The distance to an independent random subspace has a sub-Gaussian additive lower tail
around the square root of its actual codimension. Coordinate second moments may exceed one. -/
theorem measureReal_infDist_lt_sqrt_finrank_orthogonal_sub_le_of_indepFun
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUX : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ X i ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
        √(Module.finrank ℝ (U ω)ᗮ : ℝ) - t} ≤
      2 * exp (-t ^ 2 / (3200 * (K : ℝ) ^ 2)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht
  · simp only [sq, zero_mul, neg_zero, zero_div, exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  by_cases hK : 1 ≤ (K : ℝ)
  · exact (measureReal_mono (additive_lower_tail_subset hvar U ht)).trans
      (normalized_projection_deviation_le hindep hX hK U hU hUX ht)
  have : IsEmpty ι := ⟨fun i ↦ hK ((hvar i).trans (hX i).integral_sq_le)⟩
  have hempty : {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
      √(Module.finrank ℝ (U ω)ᗮ : ℝ) - t} = ∅ := by
    ext ω
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sqrt_zero, zero_sub,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((neg_nonpos.mpr ht.le).trans Metric.infDist_nonneg)
  rw [hempty, measureReal_empty]
  positivity

/-- The distance to a fixed subspace has a sub-Gaussian additive lower tail around the
square root of its codimension. Coordinate second moments may exceed one. -/
theorem measureReal_infDist_lt_sqrt_finrank_orthogonal_sub_le
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) <
        √(Module.finrank ℝ Uᗮ : ℝ) - t} ≤
      2 * exp (-t ^ 2 / (3200 * (K : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_infDist_lt_sqrt_finrank_orthogonal_sub_le_of_indepFun
    hX hvar (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _) ht

/-- The lower tail is exponentially small in any lower bound `d` on the codimension.
Coordinate second moments may exceed one, and the independent subspace may have varying rank. -/
theorem measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (U : Ω → Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUX : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ X i ω) P)
    {d : ℕ} (hd : ∀ᵐ ω ∂P, d ≤ Module.finrank ℝ (U ω)ᗮ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) < (1 - ε) * √d} ≤
      2 * exp (-(ε ^ 2 * d) / (3200 * (K : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
      (1 - ε) * √d} ≤ᵐ[P]
      {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U ω : Set _) <
        √(Module.finrank ℝ (U ω)ᗮ : ℝ) - ε * √d} := by
    filter_upwards [hd] with ω hω hdist
    have hroot : √(d : ℝ) ≤ √(Module.finrank ℝ (U ω)ᗮ : ℝ) :=
      sqrt_le_sqrt (by exact_mod_cast hω)
    nlinarith
  have hbound := hindep.measureReal_infDist_lt_sqrt_finrank_orthogonal_sub_le_of_indepFun
    hX hvar U hU hUX (mul_nonneg hε (sqrt_nonneg (d : ℝ)))
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg d)] at hbound
  simpa only [Measure.real] using
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hbound

/-- For a fixed subspace, the lower tail is exponentially small in its codimension.
The coordinate second moments need only be bounded below by one. -/
theorem measureReal_infDist_lt_one_sub_mul_sqrt_finrank_orthogonal_le
    (hindep : iIndepFun X P) {K : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (hvar : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ X i ω)) (U : Set _) <
        (1 - ε) * √(Module.finrank ℝ Uᗮ : ℝ)} ≤
      2 * exp (-(ε ^ 2 * Module.finrank ℝ Uᗮ) / (3200 * (K : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun hX hvar (fun _ ↦ U)
    aemeasurable_const (indepFun_const_left _ _) (.of_forall fun _ ↦ le_rfl) hε

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory.iIndepFun

section Complex

open scoped ComplexOrder

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℂ}
  {K : ℝ≥0}

-- The complex conditional Hanson–Wright bound for the matrix of `c T • T`, where `T` is the
-- projection onto the orthogonal complement and `c` is a measurable real weight. The center is
-- written through the projection matrix. As `T` has squared Frobenius norm the codimension and
-- operator norm at most one, the norm bounds reduce to bounds on `c T ^ 2` times the
-- codimension and on `|c T|`.
private theorem measureReal_abs_mul_norm_infDist_sq_sub_sum_diag_gt_le_complex [DecidableEq ι]
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (U : Ω → Submodule ℂ (EuclideanSpace ℂ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUZ : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ Z i ω) P)
    {c : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) → ℝ} (hc : Measurable c) {F op : ℝ}
    (hF : ∀ᵐ ω ∂P, c (U ω)ᗮ.starProjection ^ 2 * Module.finrank ℂ (U ω)ᗮ ≤ F)
    (hop : ∀ᵐ ω ∂P, |c (U ω)ᗮ.starProjection| ≤ op) (t : ℝ) :
    P.real {ω | t < |c (U ω)ᗮ.starProjection| *
        ‖(Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U ω : Set _) : ℂ) ^ 2 -
          ∑ i, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (U ω)ᗮ.starProjection i i *
            ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)‖} ≤
      2 * exp (-(1 / 150528) * min (t ^ 2 / ((K : ℝ) ^ 2 * F)) (t / ((K : ℝ) * op))) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have he : Measurable e.symm := Matrix.continuous_toEuclideanCLM_symm.measurable
  let g (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ := (c T : ℂ) • e.symm T
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  have hgF : ∀ᵐ ω ∂P, ∑ i, ∑ j, ‖g (U ω)ᗮ.starProjection i j‖ ^ 2 ≤ F := by
    filter_upwards [hF] with ω hω
    simpa only [g, e, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      (U ω)ᗮ.sum_norm_sq_toEuclideanCLM_symm_starProjection, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] using hω
  have hgop : ∀ᵐ ω ∂P, ‖g (U ω)ᗮ.starProjection‖ ≤ op := by
    filter_upwards [hop] with ω hω
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (U ω)ᗮ.l2_opNorm_toEuclideanCLM_symm_starProjection_le).trans hω
  have hbound := hindep.measureReal_norm_star_dotProduct_mulVec_sub_sum_diag_gt_le_of_ae_bound
    hZ (hg.comp_aemeasurable hU) (hUZ.comp hg measurable_id) hgF hgop (t := t)
  simp only [g, e, Function.comp_apply, Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub,
    (U _).star_dotProduct_toEuclideanCLM_symm_starProjection_orthogonal, norm_mul,
    Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

/-- Squared distance from a complex random vector to an independent random subspace of
codimension at most `d` concentrates around the codimension. The coordinates are independent,
have unit second moments, and are sub-Gaussian with variance proxy `‖u‖ ^ 2 * K` in every
real direction `re (star u * z)`; the real and imaginary parts of a coordinate may be
dependent. -/
theorem measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_of_indepFun_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = 1)
    (U : Ω → Submodule ℂ (EuclideanSpace ℂ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUZ : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ Z i ω) P)
    {d : ℕ} (hd : ∀ᵐ ω ∂P, Module.finrank ℂ (U ω)ᗮ ≤ d) (t : ℝ) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U ω : Set _) ^ 2 -
        Module.finrank ℂ (U ω)ᗮ|} ≤
      2 * exp (-(1 / 150528) * min (t ^ 2 / ((K : ℝ) ^ 2 * d)) (t / K)) := by
  classical
  have htr (ω : Ω) : ∑ i, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
      (U ω)ᗮ.starProjection i i = (Module.finrank ℂ (U ω)ᗮ : ℂ) := by
    simpa only [Matrix.trace, Matrix.diag] using
      (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection
  have hbound := measureReal_abs_mul_norm_infDist_sq_sub_sum_diag_gt_le_complex hindep hZ U hU
    hUZ (c := fun _ ↦ 1) measurable_const (F := d) (op := 1) (by simpa using hd)
    (.of_forall fun _ ↦ abs_one.le) t
  simp only [abs_one, one_mul, mul_one, hvar, Complex.ofReal_one, htr] at hbound
  exact_mod_cast hbound

/-- Squared distance from a complex random vector to a fixed subspace concentrates around its
codimension, for independent directionally sub-Gaussian coordinates with unit second
moments. -/
theorem measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = 1)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (t : ℝ) :
    P.real {ω | t < |Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U : Set _) ^ 2 -
        Module.finrank ℂ Uᗮ|} ≤
      2 * exp (-(1 / 150528) *
        min (t ^ 2 / ((K : ℝ) ^ 2 * Module.finrank ℂ Uᗮ)) (t / K)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_abs_infDist_sq_sub_finrank_orthogonal_gt_le_of_indepFun_complex
    hZ hvar (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _)
    (.of_forall fun _ ↦ le_rfl) t

-- Second moments at least one make the real part of the Hanson–Wright center at least the
-- codimension, since the projection matrix has nonnegative diagonal.
private lemma finrank_orthogonal_sub_infDist_sq_le_norm_complex [DecidableEq ι]
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P) (U : Submodule ℂ (EuclideanSpace ℂ ι)) (z : ι → ℂ) :
    (Module.finrank ℂ Uᗮ : ℝ) - Metric.infDist (WithLp.toLp 2 z) (U : Set _) ^ 2 ≤
      ‖(Metric.infDist (WithLp.toLp 2 z) (U : Set _) : ℂ) ^ 2 -
        ∑ i, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm Uᗮ.starProjection i i *
          ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)‖ := by
  let A := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm Uᗮ.starProjection
  let a := Metric.infDist (WithLp.toLp 2 z) (U : Set _)
  have hp : IsStarProjection A :=
    isStarProjection_starProjection.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
  have hcenter : (Module.finrank ℂ Uᗮ : ℝ) ≤
      (∑ i, A i i * ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)).re := by
    have htr : (Module.finrank ℂ Uᗮ : ℝ) = ∑ i, (A i i).re := by
      have h := congrArg Complex.re Uᗮ.trace_toEuclideanCLM_symm_starProjection
      simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.natCast_re] using h.symm
    rw [htr, Complex.re_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Complex.re_mul_ofReal]
      exact le_mul_of_one_le_right (Complex.nonneg_iff.mp (hp.diag_nonneg i)).1 (hvar i)
  calc (Module.finrank ℂ Uᗮ : ℝ) - a ^ 2
      ≤ (∑ i, A i i * ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)).re - a ^ 2 := by linarith
    _ = ((∑ i, A i i * ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)) - (a : ℂ) ^ 2).re := by
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ ≤ ‖(a : ℂ) ^ 2 - ∑ i, A i i * ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)‖ := by
      rw [norm_sub_rev]
      exact Complex.re_le_norm _

/-- Lower tail of the squared distance from a complex random vector to an independent random
subspace of codimension at most `d`. The coordinates are independent and directionally
sub-Gaussian, and their second moments need only be at least one. -/
theorem measureReal_infDist_sq_lt_finrank_orthogonal_sub_le_of_indepFun_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (U : Ω → Submodule ℂ (EuclideanSpace ℂ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUZ : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ Z i ω) P)
    {d : ℕ} (hd : ∀ᵐ ω ∂P, Module.finrank ℂ (U ω)ᗮ ≤ d) (t : ℝ) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U ω : Set _) ^ 2 <
        Module.finrank ℂ (U ω)ᗮ - t} ≤
      2 * exp (-(1 / 150528) * min (t ^ 2 / ((K : ℝ) ^ 2 * d)) (t / K)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hbound := measureReal_abs_mul_norm_infDist_sq_sub_sum_diag_gt_le_complex hindep hZ U hU
    hUZ (c := fun _ ↦ 1) measurable_const (F := d) (op := 1) (by simpa using hd)
    (.of_forall fun _ ↦ abs_one.le) t
  simp only [abs_one, one_mul, mul_one] at hbound
  refine (measureReal_mono fun ω hω ↦ ?_).trans hbound
  simp only [Set.mem_ofPred_eq] at hω
  exact lt_of_lt_of_le (by linarith)
    (finrank_orthogonal_sub_infDist_sq_le_norm_complex hvar (U ω) (fun i ↦ Z i ω))

/-- Lower tail of the squared distance from a complex random vector to a fixed subspace, for
independent directionally sub-Gaussian coordinates with second moments at least one. -/
theorem measureReal_infDist_sq_lt_finrank_orthogonal_sub_le_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (t : ℝ) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U : Set _) ^ 2 <
        Module.finrank ℂ Uᗮ - t} ≤
      2 * exp (-(1 / 150528) *
        min (t ^ 2 / ((K : ℝ) ^ 2 * Module.finrank ℂ Uᗮ)) (t / K)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_infDist_sq_lt_finrank_orthogonal_sub_le_of_indepFun_complex
    hZ hvar (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _)
    (.of_forall fun _ ↦ le_rfl) t

-- Below `(1 - ε) * √d` with `d` at most the codimension, the squared distance normalized by the
-- codimension falls more than `ε` below the normalized Hanson–Wright center.
private lemma infDist_lt_normalized_deviation_complex [DecidableEq ι]
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P) (U : Submodule ℂ (EuclideanSpace ℂ ι)) (z : ι → ℂ)
    {d : ℕ} (hd : d ≤ Module.finrank ℂ Uᗮ) {ε : ℝ}
    (hdist : Metric.infDist (WithLp.toLp 2 z) (U : Set _) < (1 - ε) * √d) :
    ε < (Module.finrank ℂ Uᗮ : ℝ)⁻¹ *
      ‖(Metric.infDist (WithLp.toLp 2 z) (U : Set _) : ℂ) ^ 2 -
        ∑ i, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm Uᗮ.starProjection i i *
          ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ)‖ := by
  have ha : 0 ≤ Metric.infDist (WithLp.toLp 2 z) (U : Set _) := Metric.infDist_nonneg
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by
    simp only [h, CharP.cast_eq_zero, sqrt_zero, mul_zero] at hdist
    exact not_lt.mpr ha hdist)
  have hr : (d : ℝ) ≤ Module.finrank ℂ Uᗮ := by exact_mod_cast hd
  have hrpos : (0 : ℝ) < Module.finrank ℂ Uᗮ := hdpos.trans_le hr
  have hgap := finrank_orthogonal_sub_infDist_sq_le_norm_complex hvar U z
  rw [inv_mul_eq_div, lt_div_iff₀ hrpos]
  rcases lt_or_ge ε 0 with hε | hε
  · exact (mul_neg_of_neg_of_pos hε hrpos).trans_le (norm_nonneg _)
  -- Here `0 ≤ ε < 1`, so the squared distance is below `(1 - ε) ^ 2 * d ≤ (1 - ε) * r`.
  have hroot : 0 ≤ √(d : ℝ) := sqrt_nonneg _
  have hε1 : 0 < 1 - ε := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hroot]
  have hsq : Metric.infDist (WithLp.toLp 2 z) (U : Set _) ^ 2 < (1 - ε) ^ 2 * d := by
    have h := mul_self_lt_mul_self ha hdist
    nlinarith [sq_sqrt hdpos.le]
  have h1 := mul_nonneg (mul_nonneg hε1.le hε) hdpos.le
  have h2 := mul_nonneg hε1.le (sub_nonneg.mpr hr)
  exact lt_of_lt_of_le (by nlinarith) hgap

/-- The distance from a complex random vector to an independent random subspace falls below
`(1 - ε) * √d` with probability exponentially small in any almost sure lower bound `d` on the
codimension. The coordinates are independent and directionally sub-Gaussian, their second
moments need only be at least one, and the subspace may have varying rank. -/
theorem measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (U : Ω → Submodule ℂ (EuclideanSpace ℂ ι))
    (hU : AEMeasurable (fun ω ↦ (U ω)ᗮ.starProjection) P)
    (hUZ : IndepFun (fun ω ↦ (U ω)ᗮ.starProjection) (fun ω i ↦ Z i ω) P)
    {d : ℕ} (hd : ∀ᵐ ω ∂P, d ≤ Module.finrank ℂ (U ω)ᗮ) (ε : ℝ) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U ω : Set _) < (1 - ε) * √d} ≤
      2 * exp (-(1 / 150528) * min (ε ^ 2 * d / (K : ℝ) ^ 2) (ε * d / K)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp only [CharP.cast_eq_zero, mul_zero, zero_div, min_self, exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  -- Normalize the projection matrix by its trace, which is the codimension.
  let c (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : ℝ :=
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T).trace.re⁻¹
  have hc (ω : Ω) : |c (U ω)ᗮ.starProjection| = (Module.finrank ℂ (U ω)ᗮ : ℝ)⁻¹ := by
    simp only [c, (U ω)ᗮ.trace_toEuclideanCLM_symm_starProjection, Complex.natCast_re, abs_inv,
      Nat.abs_cast]
  have hcm : Measurable c := by
    have he : Measurable (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm :=
      Matrix.continuous_toEuclideanCLM_symm.measurable
    dsimp only [c]
    fun_prop
  have hd' : ∀ᵐ ω ∂P, (d : ℝ) ≤ Module.finrank ℂ (U ω)ᗮ := hd.mono fun _ h ↦ by exact_mod_cast h
  have hbound := measureReal_abs_mul_norm_infDist_sq_sub_sum_diag_gt_le_complex hindep hZ U hU
    hUZ hcm (F := (d : ℝ)⁻¹) (op := (d : ℝ)⁻¹)
    (hd'.mono fun ω hr ↦ by
      rw [← sq_abs, hc, sq, mul_assoc, inv_mul_cancel₀ (hdpos.trans_le hr).ne', mul_one]
      exact inv_anti₀ hdpos hr)
    (hd'.mono fun ω hr ↦ (hc ω).trans_le (inv_anti₀ hdpos hr)) ε
  have hmin : min (ε ^ 2 / ((K : ℝ) ^ 2 * (d : ℝ)⁻¹)) (ε / ((K : ℝ) * (d : ℝ)⁻¹)) =
      min (ε ^ 2 * d / (K : ℝ) ^ 2) (ε * d / K) := by
    congr 1 <;> rw [div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div]
  rw [hmin] at hbound
  -- Below `(1 - ε) * √d`, the normalized squared distance falls `ε` below its center.
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hbound
  filter_upwards [hd] with ω hω hdist
  rw [hc]
  exact infDist_lt_normalized_deviation_complex hvar (U ω) (fun i ↦ Z i ω) hω hdist

/-- The distance from a complex random vector to a fixed subspace falls below a fixed fraction of
the square root of its codimension with probability exponentially small in the codimension. The
coordinate second moments need only be bounded below by one. -/
theorem measureReal_infDist_lt_one_sub_mul_sqrt_finrank_orthogonal_le_complex
    (hindep : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (hvar : ∀ i, 1 ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (ε : ℝ) :
    P.real {ω | Metric.infDist (WithLp.toLp 2 (fun i ↦ Z i ω)) (U : Set _) <
        (1 - ε) * √(Module.finrank ℂ Uᗮ : ℝ)} ≤
      2 * exp (-(1 / 150528) * min (ε ^ 2 * Module.finrank ℂ Uᗮ / (K : ℝ) ^ 2)
        (ε * Module.finrank ℂ Uᗮ / K)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact hindep.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun_complex hZ hvar
    (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _) (.of_forall fun _ ↦ le_rfl) ε

end Complex

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory

open Metric Module Set

variable {ι : Type*} [Fintype ι]

/-- **Distance concentration for bounded i.i.d. coordinates.** Let `ν` be a law on `ℂ` with mean
`m`, whose deviations from `m` are bounded by `b` and have second moment at least `σ ^ 2`. For a
vector with i.i.d. coordinates of law `ν`, the distance from the centred vector to a subspace `U`
falls below `(1 - ε) σ √d`, for any `d` at most the codimension of `U`, with probability at most
`2 exp (-c min (ε² d / K²) (ε d / K))`, where `K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
theorem measureReal_pi_infDist_sub_const_lt_le {ν : Measure ℂ} [IsProbabilityMeasure ν]
    {b σ : ℝ≥0} (hb : ∀ᵐ w ∂ν, ‖w - ∫ v, v ∂ν‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂ν‖ ^ 2 ∂ν)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) {d : ℕ} (hd : d ≤ finrank ℂ Uᗮ) (ε : ℝ) :
    (Measure.pi fun _ : ι ↦ ν).real
        {x | infDist (WithLp.toLp 2 fun i ↦ x i - ∫ v, v ∂ν) (U : Set _) < (1 - ε) * σ * √d} ≤
      2 * Real.exp (-(1 / 150528) *
        min (ε ^ 2 * d / (((b : ℝ) / σ) ^ 2) ^ 2) (ε * d / ((b : ℝ) / σ) ^ 2)) := by
  set m := ∫ v, v ∂ν
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- For `σ = 0` the event is empty.
    refine (measureReal_mono (s₂ := ∅) fun x hx ↦ ?_).trans
      (by simp only [measureReal_empty]; positivity)
    exact lt_irrefl 0 (infDist_nonneg.trans_lt (hx.trans_eq (by simp)))
  have hσ' : (0 : ℝ) < σ := hσ
  let P := Measure.pi fun _ : ι ↦ ν
  let Z (i : ι) (x : ι → ℂ) : ℂ := (σ : ℝ)⁻¹ • (x i - m)
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ w ↦ (σ : ℝ)⁻¹ • (w - m)) fun _ ↦ by fun_prop
  have hint : Integrable (fun w : ℂ ↦ w) ν := by
    refine (Integrable.of_bound (C := b) (by fun_prop) hb).add (integrable_const m) |>.congr ?_
    exact .of_forall fun w ↦ by simp
  have hZ (i : ι) (u : ℂ) :
      HasSubgaussianMGF (fun x ↦ (star u * Z i x).re) (‖u‖₊ ^ 2 * (b / σ) ^ 2) P := by
    refine hasSubgaussianMGF_re_star_mul_of_norm_le (by fun_prop) ?_ ?_ u
    · filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ ν) i).ae hb] with x hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ'.le), NNReal.coe_div,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hx hσ'.le
    · rw [integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
        (f := fun w : ℂ ↦ (σ : ℝ)⁻¹ • (w - m)) (by fun_prop), integral_smul,
        integral_sub hint (integrable_const m)]
      simp [m]
  have hvar' (i : ι) : 1 ≤ ∫ x, ‖Z i x‖ ^ 2 ∂P := by
    rw [integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
      (f := fun w : ℂ ↦ ‖(σ : ℝ)⁻¹ • (w - m)‖ ^ 2) (by fun_prop)]
    simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_of_nonneg
      (inv_nonneg.2 hσ'.le), inv_pow]
    rwa [le_inv_mul_iff₀ (by positivity), mul_one]
  have h := hindep.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun_complex hZ hvar'
    (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _) (.of_forall fun _ ↦ hd) ε
  refine (measureReal_mono fun x hx ↦ ?_).trans (h.trans_eq (by norm_cast))
  have hscale : infDist (WithLp.toLp 2 fun i ↦ Z i x) (U : Set _) =
      (σ : ℝ)⁻¹ * infDist (WithLp.toLp 2 fun i ↦ x i - m) (U : Set _) := by
    rw [← infDist_smul_of_smul_mem (fun t _ ξ hξ ↦ U.smul_of_tower_mem t hξ)
      (inv_pos.2 hσ'), ← WithLp.toLp_smul]
    simp only [Z, Pi.smul_def]
  simp only [mem_ofPred_eq] at hx ⊢
  rw [hscale, inv_mul_lt_iff₀ hσ']
  linarith

end ProbabilityTheory
