/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IsotropicConstant.Basic
public import TauCeti.MeasureTheory.Measure.LogConcave
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope
import TauCeti.MeasureTheory.Constructions.BorelSpace.AffineEquiv
import TauCeti.MeasureTheory.Function.EssSup.RNDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedMeasure
import TauCeti.MeasureTheory.Measure.Haar.AffineEquiv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Euclidean balls minimize the isotropic constant

Among probability measures on a real inner product space of dimension `n`, absolutely continuous
with a bounded density and a finite second moment, the uniform measures of balls have the least
isotropic constant (`MeasureTheory.Measure.isotropicConstant_cond_ball_le`). Its value is
`((n + 2) ^ (1 / 2) * ω_n ^ (1 / n))⁻¹`, where `ω_n` is the volume of the unit ball
(`TauCeti.isotropicConstant_cond_ball`). It is at least `1 / √(2πe)` in every dimension and
converges to `1 / √(2πe)` as `n → ∞`, so `1 / √(2πe)` is the best universal lower bound
(`MeasureTheory.Measure.inv_sqrt_two_pi_exp_one_le_isotropicConstant`).

The comparison rests on the bathtub principle: a ball `B` centred at `c` minimizes the second moment
`∫ ‖x - c‖ ^ 2` among the probability measures of density at most `(volume B)⁻¹`, in particular
among the uniform measures of sets with the volume of `B`
(`TauCeti.integral_norm_sub_sq_cond_ball_le`). Apply this to the isotropic image of a measure, whose
second moment is `n`. No log-concavity is needed; for a log-concave probability measure, and for the
uniform measure of a convex body, the hypotheses hold automatically
(`MeasureTheory.Measure.HasLogConcaveDensity.isotropicConstant_cond_ball_le`,
`ConvexBody.isotropicConstant_cond_closedBall_le`).

## References

* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit
  ball of a normed n-dimensional space*, in *Geometric Aspects of Functional Analysis (1987–88)*,
  Lecture Notes in Mathematics 1376, Springer, 1989, pp. 64–104.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapters 2 and 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module Metric Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Balls minimize the second moment -/

/-- **A ball minimizes the second moment about its center.** Let `μ` be a probability measure whose
density is at most `(volume B)⁻¹`, where `B = ball c r`. Then
`∫ ‖x - c‖ ^ 2` is at least as large for `μ` as for the uniform measure of `B`. In particular this
holds for the uniform measure of a set with the volume of `B`. -/
theorem integral_norm_sub_sq_cond_ball_le {μ : Measure E} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {c : E} {r : ℝ} (hμ : μ ≤ (volume (ball c r))⁻¹ • volume) :
    ∫ x, ‖x - c‖ ^ 2 ∂volume[|ball c r] ≤ ∫ x, ‖x - c‖ ^ 2 ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · simpa [ball_eq_empty.2 hr] using integral_nonneg fun x ↦ sq_nonneg ‖x - c‖
  have h0 : volume (ball c r) ≠ 0 := (measure_ball_pos volume c hr).ne'
  have htop : volume (ball c r) ≠ ∞ := measure_ball_lt_top.ne
  have hcond : volume[|ball c r] = ((volume (ball c r))⁻¹ • volume).restrict (ball c r) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul]
  have hint : Integrable (fun x ↦ ‖x - c‖ ^ 2) μ :=
    (h2.sub (memLp_const c)).integrable_norm_pow two_ne_zero
  have hunit : ((volume (ball c r))⁻¹ • volume : Measure E) (ball c r) = 1 := by
    simp [ENNReal.inv_mul_cancel h0 htop]
  have key := setLIntegral_le_lintegral_of_restrict_le (μ := μ) (c := ENNReal.ofReal (r ^ 2))
    (f := fun x ↦ ENNReal.ofReal (‖x - c‖ ^ 2)) measurableSet_ball
    (hunit.trans_ne ENNReal.one_ne_top)
    (Measure.restrict_mono_measure hμ _) (by rw [hunit, measure_univ])
    (.of_forall fun x hx ↦ by
      have := (mem_ball_iff_norm.1 hx).le
      gcongr)
    (.of_forall fun x hx ↦ by
      have := not_lt.1 (mem_ball_iff_norm.not.1 hx)
      gcongr)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity) (by fun_prop), hcond]
  exact ENNReal.toReal_mono hint.lintegral_lt_top.ne key

/-! ### The isotropic constant of a ball -/

/-- The uniform measure of a ball of radius `r` centred at the origin, in dimension `n`, is centred
with covariance operator `(r ^ 2 / (n + 2)) • id`. -/
theorem isCenteredWithCovariance_cond_ball {r : ℝ} (hr : 0 < r) :
    IsCenteredWithCovariance id ((r ^ 2 / (finrank ℝ E + 2)) • LinearMap.id)
      (volume[|ball (0 : E) r]) := by
  rw [← Probability.uniformBallMeasure_of_ne_zero hr.ne',
    isCenteredWithCovariance_iff_covarianceBilin]
  refine ⟨Probability.memLp_id_uniformBallMeasure 0 r 2,
    Probability.integral_id_uniformBallMeasure 0 hr.le, fun u v ↦ ?_⟩
  rw [Measure.map_id, Probability.covarianceBilin_uniformBallMeasure 0 hr.le]
  simp [innerSL_apply_apply ℝ, inner_smul_right]

/-- The isotropic constant of a ball centred at the origin, before simplification of the radius. -/
private theorem isotropicConstant_cond_ball_zero [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (volume[|ball (0 : E) r]).isotropicConstant =
      (volume (ball (0 : E) r))⁻¹.toReal ^ (finrank ℝ E : ℝ)⁻¹ * √(r ^ 2 / (finrank ℝ E + 2)) := by
  rw [(isCenteredWithCovariance_cond_ball hr).isotropicConstant_eq_mul,
    essSup_rnDeriv_cond (measure_ball_pos volume 0 hr).ne']

/-- **The isotropic constant of a ball** in dimension `n ≥ 1` is `(√(n + 2) * ω ^ (1 / n))⁻¹`, where
`ω` is the volume of the unit ball. -/
theorem isotropicConstant_cond_ball [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    (volume[|ball c r]).isotropicConstant =
      (√(finrank ℝ E + 2) * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹)⁻¹ := by
  have hc : ball c r = AffineEquiv.constVAdd ℝ E c '' ball 0 r := by
    simp [Set.image_add_left]
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  rw [hc, AffineEquiv.isotropicConstant_cond_image, isotropicConstant_cond_ball_zero hr,
    Measure.addHaar_ball volume (0 : E) hr.le, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← Measure.real, Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) measureReal_nonneg, Real.pow_rpow_inv_natCast hr.le hn,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le]
  field_simp

/-- A closed ball has the isotropic constant of the open one. -/
theorem isotropicConstant_cond_closedBall (c : E) {r : ℝ} (hr : r ≠ 0) :
    (volume[|closedBall c r]).isotropicConstant = (volume[|ball c r]).isotropicConstant := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero volume c hr,
    measure_congr (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume c r hr)]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The comparison with balls for a measure in isotropic position. -/
private theorem isotropicConstant_cond_ball_le_of_isCenteredWithCovariance [Nontrivial E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (h : IsCenteredWithCovariance id LinearMap.id μ)
    (hbdd : essSup (μ.rnDeriv volume) volume ≠ ∞) (c : E) {r : ℝ} (hr : 0 < r) :
    (volume[|ball c r]).isotropicConstant ≤ μ.isotropicConstant := by
  set M := essSup (μ.rnDeriv volume) volume
  have hM0 : M ≠ 0 := essSup_rnDeriv_ne_zero hac (IsProbabilityMeasure.ne_zero μ)
  -- The ball centred at `0` whose uniform density is the supremum `M` of that of `μ`.
  obtain ⟨s, hs0, hvol⟩ := (volume : Measure E).exists_nonneg_addHaar_ball_eq
    (ENNReal.inv_ne_top.2 hM0)
  have hs : 0 < s := hs0.lt_of_ne fun h ↦ hbdd (by simpa [← h] using hvol.symm)
  have hle := integral_norm_sub_sq_cond_ball_le h.memLp (c := 0) (r := s)
    (by rw [hvol, inv_inv]; exact le_essSup_rnDeriv_smul hac)
  have : IsProbabilityMeasure (volume[|ball (0 : E) s]) :=
    cond_isProbabilityMeasure_of_finite (measure_ball_pos volume 0 hs).ne' measure_ball_lt_top.ne
  have hB := (isCenteredWithCovariance_cond_ball (E := E) hs).integral_norm_sq
  have hμ := h.integral_norm_sq
  simp only [id_eq, map_smul, LinearMap.trace_id, smul_eq_mul] at hB hμ
  simp only [sub_zero, hB, hμ] at hle
  have hs1 : s ^ 2 / (finrank ℝ E + 2) ≤ 1 :=
    (mul_le_iff_le_one_left (Nat.cast_pos.2 finrank_pos)).1 hle
  rw [isotropicConstant_cond_ball c hr, ← isotropicConstant_cond_ball 0 hs,
    isotropicConstant_cond_ball_zero hs, hvol, inv_inv, h.isotropicConstant_eq]
  exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 hs1)

/-- **Balls minimize the isotropic constant.** A probability measure with a bounded density and a
finite second moment has an isotropic constant at least that of a ball. -/
theorem isotropicConstant_cond_ball_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (h2 : MemLp id 2 μ) (hbdd : essSup (μ.rnDeriv volume) volume ≠ ∞) (c : E)
    {r : ℝ} (hr : 0 < r) : (volume[|ball c r]).isotropicConstant ≤ μ.isotropicConstant := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  obtain ⟨T, hT⟩ := (exists_affineEquiv_isCenteredWithCovariance_id_iff h2).2 fun u hu ↦
    variance_inner_pos_of_absolutelyContinuous (ρ := volume) (IsProbabilityMeasure.ne_zero μ)
      aemeasurable_id (by rwa [Measure.map_id]) hu (h2.const_inner u)
  have hemb := T.measurableEmbedding_of_finiteDimensional
  obtain ⟨a, ha0, ha, hmap⟩ := T.exists_map_addHaar_eq_smul_addHaar volume (volume : Measure E)
  have hac' : μ.map T ≪ volume :=
    (hac.map hemb.measurable).trans (hmap ▸ Measure.smul_absolutelyContinuous)
  rw [← isotropicConstant_map_affineEquiv μ T]
  refine isotropicConstant_cond_ball_le_of_isCenteredWithCovariance hac'
    ((isCenteredWithCovariance_id_map_iff hemb.measurable.aemeasurable).2 hT) ?_ c hr
  rw [hemb.essSup_rnDeriv_map μ volume ha0 ha hmap]
  exact ENNReal.mul_ne_top ha hbdd

end MeasureTheory.Measure

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Balls minimize the isotropic constant among sets.** The uniform measure of a set of positive
volume with a finite second moment has an isotropic constant at least that of a ball. -/
theorem isotropicConstant_cond_ball_le_cond {K : Set E} (h0 : volume K ≠ 0)
    (h2 : MemLp id 2 (volume.restrict K)) (c : E) {r : ℝ} (hr : 0 < r) :
    (volume[|ball c r]).isotropicConstant ≤ (volume[|K]).isotropicConstant := by
  have := cond_isProbabilityMeasure_of_finite h0
    (measure_ne_top_of_memLp_id two_ne_zero ENNReal.ofNat_ne_top h2)
  refine Measure.isotropicConstant_cond_ball_le cond_absolutelyContinuous
    (h2.smul_measure (ENNReal.inv_ne_top.2 h0)) ?_ c hr
  rw [essSup_rnDeriv_cond h0]
  exact ENNReal.inv_ne_top.2 h0

/-- **The Euclidean ball minimizes the isotropic constant of convex bodies**: `L_B ≤ L_K` for the
closed unit ball `B` and every convex body `K` with nonempty interior. -/
theorem _root_.ConvexBody.isotropicConstant_cond_closedBall_le (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (volume[|closedBall (0 : E) 1]).isotropicConstant ≤
      (volume[|(K : Set E)]).isotropicConstant := by
  rw [isotropicConstant_cond_closedBall 0 one_ne_zero]
  exact isotropicConstant_cond_ball_le_cond (Measure.measure_pos_of_nonempty_interior volume hK).ne'
    (continuous_id.memLp_restrict_of_isBounded K.isBounded 2) 0 one_pos

/-! ### The universal lower bound -/

/-- The logarithm of the isotropic constant of a ball in dimension `n`. With `y = n / 2 + 1` and the
remainder `ρ = log Γ(y) - ((y - 1 / 2) log y - y + log (2π) / 2)` of Stirling's formula, it is
`-log (2πe) / 2 + (log (2πy) / 2 - 1 + ρ) / n`. -/
private theorem log_isotropicConstant_cond_ball [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r)
    {y : ℝ} (hy : y = finrank ℝ E / 2 + 1) :
    Real.log (volume[|ball c r]).isotropicConstant = -(Real.log (2 * π * Real.exp 1) / 2) +
      (Real.log (2 * π * y) / 2 - 1 + (Real.log (Real.Gamma y) -
        ((y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2))) / finrank ℝ E := by
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hy0 : 0 < y := by rw [hy]; positivity
  have hΓ : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy0
  have hω : volume.real (ball (0 : E) 1) = √π ^ finrank ℝ E / Real.Gamma y := by
    rw [Measure.real, InnerProductSpace.volume_ball, ← hy]
    simp [ENNReal.toReal_ofReal (show 0 ≤ √π ^ finrank ℝ E / Real.Gamma y by positivity)]
  have hn2 : (finrank ℝ E : ℝ) + 2 = 2 * y := by rw [hy]; ring
  have hne : (finrank ℝ E : ℝ) = 2 * (y - 1) := by rw [hy]; ring
  rw [isotropicConstant_cond_ball c hr, hω, hn2, Real.log_inv,
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) hΓ.ne', Real.log_pow,
    Real.log_sqrt pi_pos.le, Real.log_mul two_ne_zero hy0.ne',
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by positivity) hy0.ne', Real.log_mul two_ne_zero pi_pos.ne']
  have hy1 : y - 1 ≠ 0 := fun h ↦ hn.ne' (by rw [hne, h, mul_zero])
  rw [hne]
  field_simp
  ring

/-- Two-sided bounds for the isotropic constant of a ball in dimension `n ≥ 1`. -/
private theorem log_isotropicConstant_cond_ball_mem_Icc [Nontrivial E] (c : E) {r : ℝ}
    (hr : 0 < r) : Real.log (volume[|ball c r]).isotropicConstant ∈
      Set.Icc (-(Real.log (2 * π * Real.exp 1) / 2))
        (-(Real.log (2 * π * Real.exp 1) / 2) + √(3 * π) / √(finrank ℝ E)) := by
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := Nat.one_le_cast.2 finrank_pos
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = finrank ℝ E / 2 + 1 := ⟨_, rfl⟩
  have hy32 : 3 / 2 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  rw [log_isotropicConstant_cond_ball c hr hy]
  have hlow := sum_stirlingTerm_lt_log_Gamma_sub 0 hy0
  have hupp := log_Gamma_sub_lt_sum_stirlingTerm 0 hy0
  simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, stirlingTerm_one,
    Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty] at hlow hupp
  set ρ := Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2)
  constructor
  · -- `2πy ≥ 3π ≥ e²`, so the correction is nonnegative.
    have h2 : 2 ≤ Real.log (2 * π * y) := by
      rw [Real.le_log_iff_exp_le (by positivity), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, pi_gt_three]
    have : 0 ≤ (Real.log (2 * π * y) / 2 - 1 + ρ) / finrank ℝ E := by
      apply div_nonneg _ (by positivity)
      linarith
    linarith
  · -- The correction is at most `√(2πy) / n`, because `log t ≤ 2 √t` and `ρ ≤ 1 / (12 y) ≤ 1`.
    have hρ : ρ ≤ 1 := hupp.le.trans ((div_le_one (by positivity)).2 (by linarith))
    have hlog : Real.log (2 * π * y) / 2 ≤ √(3 * π) * √(finrank ℝ E) := by
      rw [← Real.log_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]
      refine (Real.log_le_self (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt ?_)
      rw [hy]
      nlinarith [pi_pos]
    have hdiv : √(3 * π) / √(finrank ℝ E) = √(3 * π) * √(finrank ℝ E) / finrank ℝ E := by
      rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]
    rw [hdiv]
    gcongr
    linarith

/-- The isotropic constant of a ball is at least `1 / √(2πe)` in every dimension. -/
theorem inv_sqrt_two_pi_exp_one_le_isotropicConstant_cond_ball (c : E) {r : ℝ} (hr : 0 < r) :
    (√(2 * π * Real.exp 1))⁻¹ ≤ (volume[|ball c r]).isotropicConstant := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Measure.isotropicConstant_of_subsingleton]
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    nlinarith [pi_gt_three, Real.add_one_le_exp 1]
  have hpos : 0 < (volume[|ball c r]).isotropicConstant := by
    rw [isotropicConstant_cond_ball c hr]
    have : 0 < volume.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    positivity
  rw [← Real.log_le_log_iff (by positivity) hpos, Real.log_inv, Real.log_sqrt (by positivity)]
  exact (log_isotropicConstant_cond_ball_mem_Icc c hr).1

/-- **The isotropic constant of Euclidean balls converges to `1 / √(2πe)`** as the dimension tends
to infinity. -/
theorem tendsto_isotropicConstant_cond_ball :
    Tendsto (fun n : ℕ ↦ (volume[|ball (0 : EuclideanSpace ℝ (Fin n)) 1]).isotropicConstant) atTop
      (𝓝 (√(2 * π * Real.exp 1))⁻¹) := by
  have hupper : Tendsto (fun n : ℕ ↦ Real.exp (-(Real.log (2 * π * Real.exp 1) / 2) +
      √(3 * π) / √(n : ℝ))) atTop (𝓝 (√(2 * π * Real.exp 1))⁻¹) := by
    have h0 : Tendsto (fun n : ℕ ↦ √(3 * π) / √(n : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have h := (Real.continuous_exp.tendsto _).comp (h0.const_add
      (-(Real.log (2 * π * Real.exp 1) / 2)))
    have hlim : Real.exp (-(Real.log (2 * π * Real.exp 1) / 2)) = (√(2 * π * Real.exp 1))⁻¹ := by
      rw [← Real.log_sqrt (by positivity), ← Real.log_inv, Real.exp_log (by positivity)]
    rwa [add_zero, hlim] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun n ↦ inv_sqrt_two_pi_exp_one_le_isotropicConstant_cond_ball 0 one_pos) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hpos := (inv_pos.2 (Real.sqrt_pos.2 (by positivity : 0 < 2 * π * Real.exp 1))).trans_le
    (inv_sqrt_two_pi_exp_one_le_isotropicConstant_cond_ball (0 : EuclideanSpace ℝ (Fin n)) one_pos)
  rw [← Real.log_le_iff_le_exp hpos]
  simpa using (log_isotropicConstant_cond_ball_mem_Icc (0 : EuclideanSpace ℝ (Fin n)) one_pos).2

end TauCeti

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- **The universal lower bound for the isotropic constant.** A probability measure with a bounded
density and a finite second moment, in any dimension, has isotropic constant at least `1 / √(2πe)`.
The constant is optimal, by `TauCeti.tendsto_isotropicConstant_cond_ball`. -/
theorem inv_sqrt_two_pi_exp_one_le_isotropicConstant (hac : μ ≪ volume) (h2 : MemLp id 2 μ)
    (hbdd : essSup (μ.rnDeriv volume) volume ≠ ∞) :
    (√(2 * π * Real.exp 1))⁻¹ ≤ μ.isotropicConstant :=
  (TauCeti.inv_sqrt_two_pi_exp_one_le_isotropicConstant_cond_ball 0 one_pos).trans
    (isotropicConstant_cond_ball_le hac h2 hbdd 0 one_pos)

namespace HasLogConcaveDensity

/-- A log-concave probability measure has an isotropic constant at least that of a ball. -/
theorem isotropicConstant_cond_ball_le (hμ : μ.HasLogConcaveDensity volume) (c : E) {r : ℝ}
    (hr : 0 < r) : (volume[|ball c r]).isotropicConstant ≤ μ.isotropicConstant :=
  Measure.isotropicConstant_cond_ball_le hμ.absolutelyContinuous (hμ.memLp_id 2 (by simp))
    hμ.essSup_rnDeriv_ne_top c hr

/-- **The isotropic constant of log-concave measures is bounded below.** Every log-concave
probability measure, in every dimension, has isotropic constant at least `1 / √(2πe)`. -/
theorem inv_sqrt_two_pi_exp_one_le_isotropicConstant (hμ : μ.HasLogConcaveDensity volume) :
    (√(2 * π * Real.exp 1))⁻¹ ≤ μ.isotropicConstant :=
  (TauCeti.inv_sqrt_two_pi_exp_one_le_isotropicConstant_cond_ball 0 one_pos).trans
    (hμ.isotropicConstant_cond_ball_le 0 one_pos)

end HasLogConcaveDensity

end MeasureTheory.Measure
