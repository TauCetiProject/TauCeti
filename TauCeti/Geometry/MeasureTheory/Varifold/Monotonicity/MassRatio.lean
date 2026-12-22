/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
public import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.MeasureTheory.Integral.Lebesgue.BallComparison
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Monotonicity of the mass ratio of a Euclidean varifold

Let `V` be a `k`-varifold of locally bounded first variation on an open set `W` of a
finite-dimensional real inner product space `E`, let `x ∈ E` and `ρ₀ > 0` with `B_ρ₀(x) ⊆ W`, and
suppose that the total first variation is controlled by the weight on the balls about `x`:

`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`.

Then `ρ ↦ e^{Λ ρ} ρ⁻ᵏ ‖V‖(B_ρ(x))` is non-decreasing on `(0, ρ₀)`
(`Euclidean.monotoneOn_ofReal_exp_mul_densityRatio_weight`, stated with the density ratio
`‖V‖(B_ρ(x)) / (ω_k ρᵏ)`). Consequently the density `Θᵏ(‖V‖, x)` exists and is finite
(`Euclidean.exists_hasDensity_weight_of_firstVariationMass_le`). For a stationary varifold `Λ = 0`:
the density ratio itself is non-decreasing on `(0, ρ₀)` whenever `B_ρ₀(x) ⊆ W`
(`Euclidean.IsStationary.monotoneOn_densityRatio_weight`), and the density exists and is finite at
every point of `W` (`Euclidean.IsStationary.exists_hasDensity_weight`).

The proof first treats a smooth cut-off `φ(‖y - x‖ / ρ)` of the ball, for a non-increasing `C¹`
profile `φ` (`Euclidean.monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div`). Testing the
weighted monotonicity identity with the weight `1`, the term with the normal part of `y - x` has
nonnegative derivative, and the first variation of the radial cut-off field is at most
`Λ ρ ∫ φ(‖y - x‖ / ρ) d‖V‖`: the integral of a radial non-increasing profile against `‖δV‖` is
controlled through the measures of the balls about `x` alone
(`TauCeti.lintegral_ofReal_comp_dist_le_of_measure_ball_le`). Profiles increasing to the indicator
of `(-∞, 1)` then give the sharp balls.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Distributions Topology NNReal ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}
  {φ : ℝ → ℝ} {x : E} {s ρ₀ : ℝ} {Λ : ℝ≥0}

/-! ### Smooth cut-offs of balls -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A radial cut-off `φ(‖y - x‖ / s)` with `φ = 0` on `[1, ∞)` vanishes off the open ball. -/
private theorem support_comp_norm_sub_div_subset (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hs : 0 < s) :
    Function.support (fun y : E ↦ φ (‖y - x‖ / s)) ⊆ ball x s := fun y hy ↦ by
  by_contra h
  rw [mem_ball, dist_eq_norm, not_lt] at h
  exact hy (hφ1 _ ((one_le_div hs).2 h))

/-- A continuous radial cut-off of a closed ball contained in `W` is integrable against the
weight. -/
private theorem integrable_comp_norm_sub_div [IsFiniteMeasureOnCompacts V] (hφ : Continuous φ)
    (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    Integrable (fun y ↦ φ (‖y - x‖ / s)) (weight V) := by
  have hsupp := (support_comp_norm_sub_div_subset (x := x) hφ1 hs).trans ball_subset_closedBall
  exact integrable_weight_of_hasCompactSupport (hφ.comp ((continuous_sub_right x).norm.div_const s))
    (HasCompactSupport.intro (isCompact_closedBall x s) fun y hy ↦ by
      by_contra h
      exact hy (hsupp h))
    ((closure_minimal hsupp isClosed_closedBall).trans hsW)

/-- **The first variation of a radial cut-off field.** If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for
`0 < t < s`, then the radial cut-off field `X(y) = φ(‖y - x‖ / s) (y - x)` of a non-increasing
`C¹` profile `φ` has `δV(X) ≤ Λ s ∫ φ(‖y - x‖ / s) d‖V‖`. -/
private theorem firstVariation_radialCutoffField_le [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V)
    (hΛ : ∀ t ∈ Ioo 0 s, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hφa : Antitone φ) (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    firstVariation V (radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs hsW) ≤
      Λ * s * ∫ y, φ (‖y - x‖ / s) ∂weight V := by
  set X := radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs hsW
  set I := ∫ y, φ (‖y - x‖ / s) ∂weight V
  have hφnn (t : ℝ) : 0 ≤ φ t := (hφ1 _ (le_max_right t 1)).symm.le.trans (hφa (le_max_left t 1))
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ hφnn _
  have hI : ENNReal.ofReal I = ∫⁻ y, ENNReal.ofReal (φ (dist y x / s)) ∂weight V := by
    simp_rw [dist_eq_norm]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_comp_norm_sub_div hφ.continuous hφ1 hs hsW) (ae_of_all _ fun y ↦ hφnn _)
  -- Pointwise, `|X(y)| = φ(‖y - x‖ / s) ‖y - x‖ ≤ s φ(‖y - x‖ / s)`.
  have hX (y : E) : ‖X y‖ₑ ≤ ENNReal.ofReal s * ENNReal.ofReal (φ (dist y x / s)) := by
    rw [← ENNReal.ofReal_mul hs.le, ← ofReal_norm, coe_radialCutoffField]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only
    rw [mul_one, norm_smul, Real.norm_of_nonneg (hφnn _), dist_eq_norm, mul_comm s]
    rcases lt_or_ge ‖y - x‖ s with h | h
    · exact mul_le_mul_of_nonneg_left h.le (hφnn _)
    · simp [hφ1 _ ((one_le_div hs).2 h)]
  -- Compare `‖δV‖` with `Λ ‖V‖` through the balls about `x`.
  have hball : ∀ t ∈ Ioo 0 s, (firstVariationMeasure V).map (↑) (ball x t) ≤
      (Λ • weight V) (ball x t) := fun t ht ↦ by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball,
      firstVariationMeasure_preimage_coe hV isOpen_ball, smul_apply, ENNReal.smul_def,
      smul_eq_mul]
    exact hΛ t ht
  have hcmp := TauCeti.lintegral_ofReal_comp_dist_le_of_measure_ball_le
    (ψ := fun t ↦ φ (t / s)) (hφ.comp (contDiff_id.div_const s))
    (fun a b hab ↦ hφa (div_le_div_of_nonneg_right hab hs.le))
    (fun t ht ↦ hφ1 _ ((one_le_div hs).2 ht)) hball
  have hδ : ‖firstVariation V X‖ₑ ≤ ENNReal.ofReal (Λ * s * I) := calc
    ‖firstVariation V X‖ₑ ≤ ∫⁻ y, ‖X y‖ₑ ∂(firstVariationMeasure V).map (↑) := by
      rw [lintegral_map (map_continuous X).eNorm.measurable measurable_subtypeVal]
      rw [firstVariationMeasure_def]
      exact Distribution.enorm_apply_le_lintegral_massMeasure hV.hasLocallyFiniteMass X
    _ ≤ ∫⁻ y, ENNReal.ofReal s * ENNReal.ofReal (φ (dist y x / s))
        ∂(firstVariationMeasure V).map (↑) := lintegral_mono hX
    _ = ENNReal.ofReal s *
        ∫⁻ y, ENNReal.ofReal (φ (dist y x / s)) ∂(firstVariationMeasure V).map (↑) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal s * ∫⁻ y, ENNReal.ofReal (φ (dist y x / s)) ∂(Λ • weight V) := by
      gcongr
    _ = ENNReal.ofReal (Λ * s * I) := by
      rw [lintegral_smul_measure, ← hI, ENNReal.smul_def, smul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal]
      ring
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hδ
  exact (le_abs_self _).trans hδ

/-- In the weighted monotonicity identity with weight `1`, the term with the normal part of
`y - x` has a nonnegative derivative in the radius when the profile `φ` is non-increasing. -/
private theorem deriv_integral_comp_norm_sub_div_mul_normal_nonneg [IsFiniteMeasureOnCompacts V]
    {ρ : ℝ} (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hφa : Antitone φ) (hρ : 0 < ρ)
    (hρW : closedBall x ρ ⊆ W) :
    0 ≤ deriv (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) *
      (1 * (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V) ρ := by
  obtain ⟨R, hρR, hRW⟩ := W.isOpen.exists_gt_closedBall_subset hρW
  have hy : Continuous fun p : W × grassmannian ℝ E k ↦ (p.1 : E) :=
    continuous_subtypeVal.comp continuous_fst
  have hPv : Continuous fun p : W × grassmannian ℝ E k ↦ (p.2 : E →L[ℝ] E) (p.1 - x) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply (hy.sub continuous_const)
  -- The normal part `|P^⊥(y - x)|² / |y - x|²` lies in `[0, 1]`.
  have hJ := hasDerivAt_integral_comp_norm_sub_div_mul (V := V) hφ hφ1 hρ hρR hRW
    (c := fun p ↦ 1 * (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2))
    (B := 1) (measurable_const.mul ((((hy.sub continuous_const).sub hPv).norm.measurable.pow_const
      2).div ((hy.sub continuous_const).norm.measurable.pow_const 2))).aestronglyMeasurable
    fun p _ ↦ by
      have h := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
        (grassmannian.isStarProjection p.2.property)).norm_sub_apply_le ((p.1 : E) - x)
      rw [one_mul, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by gcongr; exact h) (by positivity)
  rw [hJ.deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 hρ.le))
    (integral_nonpos fun p ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hφa.deriv_nonpos) (by positivity))

/-- **Monotonicity for smooth cut-offs of balls.** Let `V` have locally bounded first variation,
`B_ρ₀(x) ⊆ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. For a non-increasing `C¹`
profile `φ`, constant near `0` and vanishing on `[1, ∞)`, the function
`ρ ↦ e^{Λ ρ} ρ⁻ᵏ ∫ φ(‖y - x‖ / ρ) d‖V‖(y)` is non-decreasing on `(0, ρ₀)`. -/
theorem monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hρ₀ : ball x ρ₀ ⊆ W)
    (hΛ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hφa : Antitone φ) :
    MonotoneOn (fun ρ ↦ Real.exp (Λ * ρ) * (ρ ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / ρ) ∂weight V))
      (Ioo 0 ρ₀) := by
  have hderiv (ρ : ℝ) (hρ : ρ ∈ Ioo 0 ρ₀) : ∃ d, 0 ≤ d ∧ HasDerivAt
      (fun ρ ↦ Real.exp (Λ * ρ) * (ρ ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / ρ) ∂weight V)) d ρ := by
    obtain ⟨hρ, hρρ₀⟩ := hρ
    have hρW : closedBall x ρ ⊆ W := (closedBall_subset_ball hρρ₀).trans hρ₀
    -- The weighted monotonicity identity for the weight `1`.
    have hid := hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul (V := V)
      (h := fun _ ↦ (1 : ℝ)) hφ hφ0 hφ1 contDiffOn_const hρ hρW
    simp only [mul_one, fderiv_fun_const] at hid
    have hfd :
        ∫ p, φ (‖(p.1 : E) - x‖ / ρ) * (0 : E →L[ℝ] ℝ) ((p.2 : E →L[ℝ] E) (p.1 - x)) ∂V = 0 :=
      by simp
    rw [hfd, zero_sub] at hid
    have hJ0 := deriv_integral_comp_norm_sub_div_mul_normal_nonneg (V := V) hφ hφ1 hφa hρ hρW
    -- The first variation term is controlled by `Λ`.
    have hδ := firstVariation_radialCutoffField_le hV (fun t ht ↦ hΛ t ⟨ht.1, ht.2.trans hρρ₀⟩)
      hφ hφ0 hφ1 hφa hρ hρW
    set δ :=
      firstVariation V (radialCutoffField φ (fun _ ↦ 1) x ρ hφ hφ0 hφ1 contDiffOn_const hρ hρW)
    set I := ∫ y, φ (‖y - x‖ / ρ) ∂weight V
    have hδI : ρ ^ (-(k : ℤ) - 1) * δ ≤ Λ * (ρ ^ (-(k : ℤ)) * I) := by
      calc ρ ^ (-(k : ℤ) - 1) * δ ≤ ρ ^ (-(k : ℤ) - 1) * (Λ * ρ * I) :=
            mul_le_mul_of_nonneg_left hδ (by positivity)
        _ = Λ * (ρ ^ (-(k : ℤ)) * I) := by
            rw [zpow_sub_one₀ hρ.ne']
            field_simp
    have hexp : HasDerivAt (fun s ↦ Real.exp (Λ * s)) (Real.exp (Λ * ρ) * Λ) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul (Λ : ℝ)).exp
    refine ⟨_, ?_, hexp.mul hid⟩
    have key : 0 ≤ Λ * (ρ ^ (-(k : ℤ)) * I) + (ρ ^ (-(k : ℤ)) * deriv (fun s ↦
        ∫ p, φ (‖(p.1 : E) - x‖ / s) * (1 * (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 /
          ‖(p.1 : E) - x‖ ^ 2)) ∂V) ρ + ρ ^ (-(k : ℤ) - 1) * -δ) := by
      have := mul_nonneg (zpow_nonneg hρ.le (-(k : ℤ))) hJ0
      linarith
    convert mul_nonneg (Real.exp_pos (Λ * ρ)).le key using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 ρ₀) (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
    fun ρ hρ ↦ ?_
  · obtain ⟨d, -, hd⟩ := hderiv ρ hρ
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hρ
    obtain ⟨d, -, hd⟩ := hderiv ρ hρ
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at hρ
    obtain ⟨d, hd0, hd⟩ := hderiv ρ hρ
    rwa [hd.deriv]

/-! ### Sharp balls -/

/-- Smooth non-increasing profiles `t ↦ smoothTransition ((n + 2) (1 - t))`, equal to `1` on
`(-∞, 1 / 2]` and to `0` on `[1, ∞)`, which increase to the indicator of `(-∞, 1)`. -/
private def cutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((n + 2) * (1 - t))

private theorem contDiff_cutoffProfile (n : ℕ) : ContDiff ℝ 1 (cutoffProfile n) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))

private theorem cutoffProfile_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cutoffProfile n t :=
  Real.smoothTransition.nonneg _

private theorem cutoffProfile_le_one (n : ℕ) (t : ℝ) : cutoffProfile n t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem cutoffProfile_of_one_le {n : ℕ} {t : ℝ} (ht : 1 ≤ t) : cutoffProfile n t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

private theorem cutoffProfile_eventually_eq_one {t : ℝ} (ht : t < 1) :
    ∀ᶠ n : ℕ in atTop, cutoffProfile n t = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 - t)⁻¹
  filter_upwards [eventually_ge_atTop N] with n hn
  refine Real.smoothTransition.one_of_one_le ?_
  have h1t : 0 < 1 - t := sub_pos.2 ht
  calc (1 : ℝ) = (1 - t)⁻¹ * (1 - t) := (inv_mul_cancel₀ h1t.ne').symm
    _ ≤ (n + 2) * (1 - t) := by
      gcongr
      exact hN.trans (by exact_mod_cast (Nat.le_succ_of_le (Nat.le_succ_of_le hn)))

private theorem cutoffProfile_eventuallyEq (n : ℕ) :
    cutoffProfile n =ᶠ[𝓝 0] fun _ ↦ cutoffProfile n 0 := by
  have h (t : ℝ) (ht : t ≤ 1 / 2) : cutoffProfile n t = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  filter_upwards [Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [h t ht, h 0 (by norm_num)]

private theorem antitone_cutoffProfile (n : ℕ) : Antitone (cutoffProfile n) := fun _ _ hab ↦
  Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The smooth cut-offs of a closed ball contained in `W` give the weight of the open ball in the
limit. -/
private theorem tendsto_integral_cutoffProfile [IsFiniteMeasureOnCompacts V] (hs : 0 < s)
    (hsW : closedBall x s ⊆ W) :
    Tendsto (fun n ↦ ∫ y, cutoffProfile n (‖y - x‖ / s) ∂weight V) atTop
      (𝓝 ((weight V).real (ball x s))) := by
  rw [← integral_indicator_one measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence ((closedBall x s).indicator 1)
    (fun n ↦ ((contDiff_cutoffProfile n).continuous.comp
      ((continuous_sub_right x).norm.div_const s)).aestronglyMeasurable)
    ((integrableOn_const (weight_lt_top_of_isCompact (isCompact_closedBall x s)
      hsW).ne).integrable_indicator measurableSet_closedBall)
    (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_of_nonneg (cutoffProfile_nonneg n _)]
    by_cases hy : y ∈ closedBall x s
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact cutoffProfile_le_one n _
    · rw [indicator_of_notMem hy]
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      exact (cutoffProfile_of_one_le ((one_le_div hs).2 hy.le)).le
  · by_cases hy : y ∈ ball x s
    · rw [indicator_of_mem hy, Pi.one_apply]
      rw [mem_ball, dist_eq_norm] at hy
      exact tendsto_const_nhds.congr' ((cutoffProfile_eventually_eq_one
        ((div_lt_one hs).2 hy)).mono fun n hn ↦ hn.symm)
    · rw [indicator_of_notMem hy]
      rw [mem_ball, dist_eq_norm, not_lt] at hy
      simp only [cutoffProfile_of_one_le ((one_le_div hs).2 hy), tendsto_const_nhds]

/-- The sharp-ball monotonicity in real form. -/
private theorem monotoneOn_exp_mul_zpow_neg_mul_measureReal_ball [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hρ₀ : ball x ρ₀ ⊆ W)
    (hΛ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun ρ ↦ Real.exp (Λ * ρ) * (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)))
      (Ioo 0 ρ₀) := by
  intro σ hσ ρ hρ hσρ
  have hlim {s : ℝ} (hs : s ∈ Ioo 0 ρ₀) :=
    ((tendsto_integral_cutoffProfile (V := V) hs.1
      ((closedBall_subset_ball hs.2).trans hρ₀)).const_mul (s ^ (-(k : ℤ)))).const_mul
      (Real.exp (Λ * s))
  exact le_of_tendsto_of_tendsto' (hlim hσ) (hlim hρ) fun n ↦
    monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div hV hρ₀ hΛ
      (contDiff_cutoffProfile n) (cutoffProfile_eventuallyEq n) (fun _ ↦ cutoffProfile_of_one_le)
      (antitone_cutoffProfile n) hσ hρ hσρ

/-- The weight of a ball whose closure lies in `W` is finite. -/
private theorem weight_ball_ne_top [IsFiniteMeasureOnCompacts V] (hsW : closedBall x s ⊆ W) :
    weight V (ball x s) ≠ ∞ :=
  ((measure_mono ball_subset_closedBall).trans_lt
    (weight_lt_top_of_isCompact (isCompact_closedBall x s) hsW)).ne

/-- **The monotonicity inequality.** Let `V` have locally bounded first variation, `B_ρ₀(x) ⊆ W`
and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. Then `ρ ↦ e^{Λ ρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is
non-decreasing on `(0, ρ₀)` (Simon, *Lectures on Geometric Measure Theory*, 17.7 and 40.2). -/
theorem monotoneOn_ofReal_exp_mul_densityRatio_weight [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hρ₀ : ball x ρ₀ ⊆ W)
    (hΛ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun ρ ↦ ENNReal.ofReal (Real.exp (Λ * ρ)) * (weight V).densityRatio k x ρ)
      (Ioo 0 ρ₀) := by
  have hω : 0 < (TauCeti.unitBallVolume k).toReal :=
    ENNReal.toReal_pos (TauCeti.unitBallVolume_ne_zero k)
    (TauCeti.unitBallVolume_ne_top k)
  have heq (ρ : ℝ) (hρ : ρ ∈ Ioo 0 ρ₀) :
      ENNReal.ofReal (Real.exp (Λ * ρ)) * (weight V).densityRatio k x ρ =
        ENNReal.ofReal (Real.exp (Λ * ρ) * (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)) /
          (TauCeti.unitBallVolume k).toReal) := by
    have hw := weight_ball_ne_top (V := V) ((closedBall_subset_ball hρ.2).trans hρ₀)
    rw [Measure.densityRatio_def, Metric.eball_ofReal, ← ENNReal.ofReal_toReal hw,
      ← ENNReal.ofReal_toReal (TauCeti.unitBallVolume_ne_top k), ← ENNReal.ofReal_pow hρ.1.le,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_div_of_pos (mul_pos hω (pow_pos hρ.1 k)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def, zpow_neg, zpow_natCast]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    field_simp
  intro σ hσ ρ hρ hσρ
  simp only [heq σ hσ, heq ρ hρ]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (monotoneOn_exp_mul_zpow_neg_mul_measureReal_ball hV hρ₀ hΛ hσ hρ hσρ) hω.le)

/-- **Existence of the density.** Let `V` have locally bounded first variation, `ρ₀ > 0` with
`B_ρ₀(x) ⊆ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. Then the density
`Θᵏ(‖V‖, x)` exists and is finite (Simon, *Lectures on Geometric Measure Theory*, 17.8 and
40.5). -/
theorem exists_hasDensity_weight_of_firstVariationMass_le [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hρ₀0 : 0 < ρ₀) (hρ₀ : ball x ρ₀ ⊆ W)
    (hΛ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    ∃ θ, θ ≠ ∞ ∧ (weight V).HasDensity k x θ := by
  set D : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (Real.exp (Λ * ρ)) * (weight V).densityRatio k x ρ
  have hD := (monotoneOn_ofReal_exp_mul_densityRatio_weight hV hρ₀ hΛ).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.2 hρ₀0) (OrderBot.bddBelow _)
  -- The factor `e^{-Λ ρ}` tends to `1`.
  have hE : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (-(Λ * ρ)))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (-(Λ * ρ))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨_, ?_, Measure.hasDensity_iff.2 <| by
    simpa using (ENNReal.Tendsto.mul hE (Or.inl one_ne_zero) hD (Or.inr ENNReal.one_ne_top)).congr
      fun ρ ↦ by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]⟩
  -- The limit is at most the finite value at `ρ₀ / 2`.
  have hmem : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨half_pos hρ₀0, half_lt_self hρ₀0⟩
  refine ne_top_of_le_ne_top ?_ (sInf_le (mem_image_of_mem D hmem))
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [Measure.densityRatio_def, Metric.eball_ofReal]
  exact (ENNReal.div_lt_top (weight_ball_ne_top ((closedBall_subset_ball hmem.2).trans hρ₀))
    (TauCeti.unitBallVolume_mul_ofReal_pow_ne_zero k hmem.1)).ne

/-- **Monotonicity for stationary varifolds.** If `V` is stationary and `B_ρ₀(x) ⊆ W`, then the
density ratio `‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem IsStationary.monotoneOn_densityRatio_weight [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hρ₀ : ball x ρ₀ ⊆ W) :
    MonotoneOn ((weight V).densityRatio k x) (Ioo 0 ρ₀) := by
  simpa using monotoneOn_ofReal_exp_mul_densityRatio_weight (Λ := 0)
    hV.hasLocallyBoundedFirstVariation hρ₀ fun t _ ↦ by simp [hV.firstVariationMass_eq_zero]

/-- **Densities of stationary varifolds.** If `V` is stationary, then the density `Θᵏ(‖V‖, x)`
exists and is finite at every point `x ∈ W`. -/
theorem IsStationary.exists_hasDensity_weight [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hx : x ∈ W) : ∃ θ, θ ≠ ∞ ∧ (weight V).HasDensity k x θ := by
  obtain ⟨ρ₀, hρ₀0, hρ₀⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact exists_hasDensity_weight_of_firstVariationMass_le (Λ := 0)
    hV.hasLocallyBoundedFirstVariation hρ₀0 hρ₀ fun t _ ↦ by simp [hV.firstVariationMass_eq_zero]

end Euclidean
