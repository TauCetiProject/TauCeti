/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Opens
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Zonal.Disk.Orthogonality
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The weighted Bergman measures of the unit disc

For a natural number `k`, `TauCeti.bergmanMeasure k` is the measure
`((k - 1) / π) (1 - |z|²) ^ (k - 2) dA` on the open unit disc. For `k ≥ 2` it is a probability
measure, and the holomorphic functions square-integrable for it form the weighted Bergman space
`A²_k` of the disc, `TauCeti.weightedBergmanSpace` for this measure. For `k = 0` and `k = 1` the
measure is zero.

## Main definitions

* `TauCeti.bergmanMeasure`: the weighted Bergman measure of the unit disc.

## Main results

* `TauCeti.bergmanMeasure_eq_zero`: the measure vanishes for `k < 2`.
* `TauCeti.ae_mem_bergmanMeasure`: the measure is concentrated on the open unit disc.
* `TauCeti.isBergmanMeasure_bergmanMeasure_iff`: it is a Bergman measure for the disc exactly for
  `k ≥ 2`, and then the weighted Bergman space is a reproducing kernel Hilbert space.
* `TauCeti.lintegral_enorm_pow_sq_bergmanMeasure`: the monomial norms
  `‖z ^ j‖² = ((k - 1 + j).choose j)⁻¹`, for `k ≥ 2`.
* `TauCeti.bergman_monomial_kernel`: these norms together with the series
  `∑ⱼ (k - 1 + j).choose j (z conj w) ^ j = (1 - z conj w) ^ (-k)` on the disc.
* `TauCeti.isProbabilityMeasure_bergmanMeasure`: the total mass is `1` for `k ≥ 2`.
* `TauCeti.integral_bergmanMeasure_of_differentiableOn`: for `k ≥ 2`, the mean of an integrable
  holomorphic function on the disc is its value at `0`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.6, pp. 309–310.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18,
  (5.171)–(5.176), pp. 234–236.

We specialize disk-polynomial orthogonality for the monomial norms. For a direct proof see
B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Analysis/Complex/Bergman/Monomial.lean`, where the weight exponent is real.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Real

namespace TauCeti

/-- The weighted Bergman measure `((k - 1) / π) (1 - |z|²) ^ (k - 2) dA` on the open unit disc. It
is a probability measure for `k ≥ 2` and zero for `k < 2`. -/
def bergmanMeasure (k : ℕ) : Measure ℂ :=
  weightedAreaMeasure (ball 0 1) fun z ↦ ((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2)

/-- The weighted Bergman measure is the weighted area measure of the unit disc with weight
`((k - 1) / π) (1 - |z|²) ^ (k - 2)`. -/
theorem bergmanMeasure_def (k : ℕ) :
    bergmanMeasure k =
      weightedAreaMeasure (ball 0 1) fun z ↦ ((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2) :=
  (rfl)

/-- The lower integral of any function against the weighted Bergman measure is the integral over
the unit disc of the function times the weight. -/
theorem lintegral_bergmanMeasure (k : ℕ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂bergmanMeasure k =
      ∫⁻ z in ball 0 1, ENNReal.ofReal (((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2)) * f z := by
  rw [bergmanMeasure_def, lintegral_weightedAreaMeasure (by fun_prop)]

/-- The weighted Bergman measure is concentrated on the open unit disc. -/
theorem ae_mem_bergmanMeasure (k : ℕ) : ∀ᵐ z ∂bergmanMeasure k, z ∈ ball (0 : ℂ) 1 := by
  rw [bergmanMeasure_def]
  exact ae_mem_weightedAreaMeasure measurableSet_ball

/-- For `k < 2` the weighted Bergman measure is zero. -/
theorem bergmanMeasure_eq_zero {k : ℕ} (hk : k < 2) : bergmanMeasure k = 0 := by
  have hk1 : (k : ℝ) - 1 ≤ 0 := sub_nonpos.2 (by exact_mod_cast Nat.lt_succ_iff.1 hk)
  have hw (z : ℂ) : ENNReal.ofReal (((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2)) = 0 := by
    rw [Nat.sub_eq_zero_of_le hk.le, pow_zero, mul_one]
    exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hk1 Real.pi_pos.le)
  rw [bergmanMeasure_def, weightedAreaMeasure_eq_withDensity, funext hw]
  exact withDensity_zero

/-- The weighted Bergman measure is a Bergman measure for the open unit disc exactly for `k ≥ 2`. -/
@[simp]
theorem isBergmanMeasure_bergmanMeasure_iff {k : ℕ} :
    IsBergmanMeasure (unitBallOpens ℂ) (bergmanMeasure k) ↔ 2 ≤ k := by
  refine ⟨fun h ↦ le_of_not_gt fun hk ↦ ?_, fun hk ↦ ?_⟩
  · -- A zero measure does not dominate Lebesgue measure on a closed disc of radius `1 / 2`.
    obtain ⟨c, -, hc⟩ := h.exists_restrict_le_smul (closedBall 0 2⁻¹) (isCompact_closedBall 0 2⁻¹)
      (by simpa using closedBall_subset_ball (x := (0 : ℂ)) (by norm_num : (2⁻¹ : ℝ) < 1))
    rw [bergmanMeasure_eq_zero hk, smul_zero] at hc
    have h0 := hc univ
    rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h0
    exact (measure_closedBall_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 2⁻¹)).not_ge h0
  · rw [bergmanMeasure_def, ← coe_unitBallOpens]
    refine isBergmanMeasure_weightedAreaMeasure (Continuous.continuousOn (by fun_prop))
      fun z hz ↦ ?_
    have hk1 : (0 : ℝ) < k - 1 := sub_pos.2 (by exact_mod_cast hk)
    have := one_sub_sq_norm_pos_of_norm_lt_one (mem_unitBallOpens.1 hz)
    positivity

instance (k : ℕ) [Fact (2 ≤ k)] : IsBergmanMeasure (unitBallOpens ℂ) (bergmanMeasure k) :=
  isBergmanMeasure_bergmanMeasure_iff.2 Fact.out

/-! ### Monomial norms -/

private theorem diskPolynomial_monomial_norm (m j : ℕ) :
    (m + 1 : ℝ) / (j + m + 1) * j.factorial / (ascPochhammer ℝ j).eval (m + 1 : ℝ) =
      ((m + 1 + j).choose j : ℝ)⁻¹ := by
  have h : (m + 1 + j) * (m + 1).ascFactorial j =
      (m + 1) * (j.factorial * (m + 1 + j).choose j) := by
    rw [← Nat.succ_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose (m + 1)]
  have hden : ((j : ℝ) + m + 1) * (ascPochhammer ℝ j).eval (m + 1 : ℝ) =
      ((m : ℝ) + 1) * j.factorial * (m + 1 + j).choose j := by
    rw [← Nat.cast_succ, ascPochhammer_nat_eq_natCast_ascFactorial, mul_assoc,
      show (j : ℝ) + m + 1 = ↑(m + 1 + j) by push_cast; ring]
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_div, hden,
    ← div_div, div_self (by positivity), one_div]

/-- **Monomial norms.** For `k ≥ 2` the square norm of `z ^ j` for the weighted Bergman measure is
`((k - 1 + j).choose j)⁻¹`. -/
theorem lintegral_enorm_pow_sq_bergmanMeasure {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    ∫⁻ z, ‖z ^ j‖ₑ ^ 2 ∂bergmanMeasure k = ((k - 1 + j).choose j : ℝ≥0∞)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let w : ℂ → ℝ := fun z ↦ (m + 1) / π * (1 - ‖z‖ ^ 2) ^ m * ‖z ^ j‖ ^ 2
  have hwc : Continuous w := by unfold w; fun_prop
  have hwint : IntegrableOn w (ball 0 1) :=
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hpos : 0 ≤ᵐ[volume.restrict (ball 0 1)] w :=
    (ae_restrict_iff' measurableSet_ball).2 <| ae_of_all _ fun z hz ↦ by
      have : 0 ≤ 1 - ‖z‖ ^ 2 :=
        sub_nonneg.2 (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le)
      simp only [w, Pi.zero_apply]
      positivity
  -- The disk polynomials with second index zero are precisely the monomials.
  have hw : ∫ z in ball (0 : ℂ) 1, w z = ((m + 1 + j).choose j : ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← diskPolynomial_monomial_norm]
    have h := integral_diskPolynomial_mul_conj (α := m) (by linarith) j 0 j 0
    rw [ite_eq_left ⟨rfl, rfl⟩] at h
    simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      ascPochhammer_zero, Polynomial.eval_one] at h
    refine Eq.trans ?_ h
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    simp only [w, diskPolynomial_zero_right, Real.rpow_natCast, mul_assoc, Complex.mul_conj,
      ← Complex.sq_norm, ← Complex.ofReal_mul]
  rw [lintegral_bergmanMeasure, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos
      (Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left _ _))), ← hw,
    ofReal_integral_eq_lintegral_ofReal hwint hpos]
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul' (by positivity)]
  simp only [w, Nat.cast_add, Nat.cast_ofNat, show (m : ℝ) + 2 - 1 = m + 1 by ring]

/-- **Monomial norms and kernel series.** For `k ≥ 2` the square norm of `z ^ j` for the weighted
Bergman measure is `((k - 1 + j).choose j)⁻¹`, and the series `∑ⱼ zʲ conj (wʲ) / ‖zʲ‖²` of the
normalized monomials has sum `(1 - z conj w) ^ (-k)` for `|z|, |w| < 1`. -/
theorem bergman_monomial_kernel {k : ℕ} (hk : 2 ≤ k) (j : ℕ) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) :
    ∫⁻ x, ‖x ^ j‖ₑ ^ 2 ∂bergmanMeasure k = ((k - 1 + j).choose j : ℝ≥0∞)⁻¹ ∧
      HasSum (fun i : ℕ ↦ ((k - 1 + i).choose i : ℂ) * (z * conj w) ^ i)
        ((1 - z * conj w) ^ (-(k : ℤ))) := by
  refine ⟨lintegral_enorm_pow_sq_bergmanMeasure hk j, ?_⟩
  have hzw := norm_mul_lt_one z (conj w) hz (by rw [Complex.norm_conj]; exact hw.le)
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (k - 1) hzw
  rw [Nat.sub_add_cancel (by omega), one_div, ← zpow_natCast, ← zpow_neg] at h
  simpa only [add_comm _ (k - 1), Nat.choose_symm_add] using h

/-- For `k ≥ 2` the weighted Bergman measure is a probability measure. -/
theorem isProbabilityMeasure_bergmanMeasure {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (bergmanMeasure k) :=
  ⟨by simpa using lintegral_enorm_pow_sq_bergmanMeasure hk 0⟩

instance (k : ℕ) [Fact (2 ≤ k)] : IsProbabilityMeasure (bergmanMeasure k) :=
  isProbabilityMeasure_bergmanMeasure Fact.out

/-- For every `k` the weighted Bergman measure is finite. -/
instance (k : ℕ) : IsFiniteMeasure (bergmanMeasure k) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [bergmanMeasure_eq_zero hk]
    infer_instance
  · have := isProbabilityMeasure_bergmanMeasure hk
    infer_instance

/-! ### The mean value property -/

/-- The mean of a holomorphic function is a radial integral, independent of the function, times its
value at the centre. -/
private theorem integral_bergmanMeasure_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (k : ℕ) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hint : Integrable f (bergmanMeasure k)) :
    ∫ z, f z ∂bergmanMeasure k = (∫ r in Ioi (0 : ℝ), r * (Iio 1).indicator
      (fun r ↦ (ENNReal.ofReal (((k : ℝ) - 1) / π * (1 - r ^ 2) ^ (k - 2))).toReal * (2 * π)) r) •
        f 0 := by
  have hm : Measurable fun z : ℂ ↦
    ENNReal.ofReal (((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2)) := by fun_prop
  have hfin : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      ENNReal.ofReal (((k : ℝ) - 1) / π * (1 - ‖z‖ ^ 2) ^ (k - 2)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [bergmanMeasure_def, weightedAreaMeasure_eq_withDensity] at hint ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm hfin] at hint
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin, ← integral_indicator measurableSet_ball,
    ((integrable_indicator_iff measurableSet_ball).2 hint).integral_eq_integral_circleMap 0,
    ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hnorm (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  by_cases h1 : r < 1
  · have hmem (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, hnorm]
    -- The mean value property on the circle of radius `r`.
    have hmean : ∫ θ in -π..π, f (circleMap 0 r θ) = (2 * π) • f 0 := by
      have hcl : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
        rw [abs_of_pos hr]
        exact closedBall_subset_ball h1
      rw [← (hf.mono hcl).diffContOnCl_ball subset_rfl |>.circleAverage,
        circleAverage_eq_integral_neg_pi_pi, smul_inv_smul₀ (by positivity)]
    simp only [indicator_of_mem (hmem _), indicator_of_mem (mem_Iio.2 h1), hnorm,
      intervalIntegral.integral_smul, hmean, smul_smul]
  · have hmem (θ : ℝ) : circleMap 0 r θ ∉ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, hnorm]
    simp [indicator_of_notMem (hmem _), indicator_of_notMem (notMem_Iio.2 (not_lt.1 h1))]

/-- **Mean value property.** For `k ≥ 2` the mean for the weighted Bergman measure of an integrable
holomorphic function on the unit disc is its value at the centre. -/
theorem integral_bergmanMeasure_of_differentiableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {k : ℕ} (hk : 2 ≤ k) {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hint : Integrable f (bergmanMeasure k)) :
    ∫ z, f z ∂bergmanMeasure k = f 0 := by
  have := isProbabilityMeasure_bergmanMeasure hk
  -- The radial factor is `1`, as the constant function `1` shows.
  have hone := integral_bergmanMeasure_eq_smul k (f := fun _ ↦ (1 : ℂ))
    (differentiableOn_const 1) (integrable_const 1)
  rw [integral_const, probReal_univ, one_smul, Complex.real_smul, mul_one,
    ← Complex.ofReal_one, Complex.ofReal_inj] at hone
  rw [integral_bergmanMeasure_eq_smul k hf hint, ← hone, one_smul]

end TauCeti
