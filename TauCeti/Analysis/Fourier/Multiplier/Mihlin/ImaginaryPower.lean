/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.MixedDeriv
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Isotropic Mihlin bounds for shifted imaginary powers

For every `a ≥ 0`, the scalar symbol `ξ ↦ (a + ‖ξ‖²) ^ (s * I / 2)`, acting on any
complex normed space, has isotropic Mihlin bound `(|s| + d) ^ d` in dimension `d`.
At `a = 0` this is the homogeneous imaginary power `ξ ↦ ‖ξ‖ ^ (s * I)`; at `a = 1`
it is the imaginary power of the Japanese bracket used for Bessel potentials. The bound uses
Steinhaus randomization at any exponent at least one. No UMD or completeness hypothesis is
needed to estimate the symbol itself.

The mixed derivatives in distinct coordinates are supplied by the complex norm-power
family in `TauCeti.Analysis.SpecialFunctions.JapaneseBracket.MixedDeriv`. Scalar phase
contraction turns their uniform weighted bounds into Rademacher bounds, including on each
dyadic orbit.
This makes the imaginary-power symbol an input to operator-valued Mihlin multiplier
estimates. Values at zero follow Mathlib's convention for complex powers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Corollary 5.5.11.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [DecidableEq ι] in
private theorem radBound_weighted_imaginaryPowerDeriv {a : ℝ} (ha : 0 ≤ a) (s : ℝ)
    {p : ℝ} (hp : 1 ≤ p) (A : Finset ι) :
    RadBound p (range fun ξ : EuclideanSpace ℝ ι ↦
      ‖WithLp.ofLp ξ‖ ^ A.card •
        (addNormSqCpowMixedDeriv a (s * I) A ξ • ContinuousLinearMap.id ℂ X))
      (∏ j ∈ Finset.range A.card, ‖(s : ℂ) * I - 2 * j‖₊) := by
  let K : ℝ≥0 := ∏ j ∈ Finset.range A.card, ‖(s : ℂ) * I - 2 * j‖₊
  have hbase : RadBound p {(K : ℂ) • ContinuousLinearMap.id ℂ X} K :=
    (radBound_singleton p _).mono Subset.rfl (by
      simpa only [nnNorm_smul, Complex.nnNorm_real, NNReal.nnNorm_eq, mul_one] using
        mul_le_mul' (le_refl K) (ContinuousLinearMap.nnNorm_id_le (𝕜 := ℂ) (E := X)))
  apply (hbase.closedBall_smul hp).mono ?_ le_rfl
  rintro _ ⟨η, rfl⟩
  have hb : ‖WithLp.ofLp η‖ ^ A.card * ‖addNormSqCpowMixedDeriv a (s * I) A η‖ ≤ K :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_ofLp_le η) _) (norm_nonneg _)).trans
      (by simpa only [K, NNReal.coe_prod, coe_nnNorm] using
        norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le ha s A η)
  have hc : ((‖WithLp.ofLp η‖ ^ A.card : ℝ) : ℂ) * addNormSqCpowMixedDeriv a (s * I) A η ∈
      Metric.closedBall (0 : ℂ) K := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hb
  rw [← smul_unitClosedBall_of_nonneg (E := ℂ) (r := (K : ℝ)) K.val_nonneg, Set.mem_smul_set] at hc
  obtain ⟨c, hc, heq⟩ := hc
  refine ⟨c, hc, _, mem_singleton _, ?_⟩
  dsimp only
  rw [smul_smul, mul_comm c, ← Complex.real_smul, heq, mul_smul, Complex.coe_smul]

/-- For every nonnegative shift `a`, the symbol `(a + ‖ξ‖²) ^ (s * I / 2)` has isotropic
Mihlin bound `(|s| + d) ^ d` in dimension `d`, on every complex normed fibre and at every
Steinhaus exponent `p ≥ 1`. The supremum norm is used for the Mihlin weights. -/
theorem mihlinBound_add_norm_sq_cpow_mul_I (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    MihlinBound p (fun ξ : EuclideanSpace ℝ ι ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (s * I / 2) • ContinuousLinearMap.id ℂ X)
      ((‖s‖₊ + Fintype.card ι) ^ Fintype.card ι) := by
  have hpos (ξ : EuclideanSpace ℝ ι) (hξ : ξ ≠ 0) : 0 < a + ‖ξ‖ ^ 2 :=
    lt_add_of_le_of_pos ha (pow_pos (norm_pos_iff.mpr hξ) 2)
  have hcont : ContinuousOn (fun ξ : EuclideanSpace ℝ ι ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (s * I / 2)) {0}ᶜ := by
    rw [← funext (addNormSqCpowMixedDeriv_empty a (s * I))]
    exact fun ξ hξ ↦ (continuousAt_addNormSqCpowMixedDeriv (s * I) ∅
      (hpos ξ hξ)).continuousWithinAt
  have hbound (ξ : EuclideanSpace ℝ ι) :
      ‖((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (s * I / 2)‖ ≤ 1 := by
    simpa only [Finset.card_empty, pow_zero, one_mul, addNormSqCpowMixedDeriv_empty,
      Finset.range_zero, Finset.prod_empty] using
        norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le ha s ∅ ξ
  have hmem : MemLp (fun ξ : EuclideanSpace ℝ ι ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (s * I / 2)) ∞ volume :=
    memLp_top_of_bound
      (measurable_of_continuousOn_compl_singleton 0 hcont).aestronglyMeasurable 1
      (.of_forall hbound)
  refine ⟨hmem.isFourierSymbol_smul_id X, fun k u hu ξ hξ ↦ ?_,
    fun _ _ _ ↦ ∅, fun A ξ ↦ addNormSqCpowMixedDeriv a (s * I) A ξ • ContinuousLinearMap.id ℂ X,
    fun A ↦ ∏ j ∈ Finset.range A.card, ‖(s : ℂ) * I - 2 * j‖₊, ?_, ?_,
    ⟨fun A ξ hξ ↦ ?_, fun A i hi ξ hξ ↦ ?_, fun A ξ ↦ ?_⟩⟩
  · have hreg : ξ ∈ mihlinRegularSet (fun _ _ _ ↦ ∅) :=
      mem_mihlinRegularSet.mpr ⟨k, u, hu, hξ, by simp⟩
    have hc := continuousAt_addNormSqCpowMixedDeriv (s * I) ∅
      (hpos ξ (ne_zero_of_mem_mihlinRegularSet hreg))
    rw [funext (addNormSqCpowMixedDeriv_empty a (s * I))] at hc
    exact (hc.smul continuousAt_const).continuousWithinAt
  · simp only [addNormSqCpowMixedDeriv_empty]
  · apply NNReal.coe_le_coe.mp
    have hb := sum_prod_range_norm_sub_two_mul_le (ι := ι) ((s : ℂ) * I)
    simpa only [NNReal.coe_sum, NNReal.coe_prod, coe_nnNorm, NNReal.coe_pow,
      NNReal.coe_add, NNReal.coe_natCast, norm_mul, Complex.norm_real, norm_I, mul_one,
      Real.norm_eq_abs] using hb
  · exact ((continuousAt_addNormSqCpowMixedDeriv _ A
      (hpos ξ (ne_zero_of_mem_mihlinRegularSet hξ))).smul
        continuousAt_const).continuousWithinAt
  · exact (hasDerivAt_addNormSqCpowMixedDeriv ((s : ℂ) * I) hi
      (hpos ξ (ne_zero_of_mem_mihlinRegularSet hξ))).smul_const (ContinuousLinearMap.id ℂ X)
  · apply (radBound_weighted_imaginaryPowerDeriv ha s hp A).mono ?_ le_rfl
    rintro _ ⟨k, -, rfl⟩
    exact mem_range_self _

/-- The homogeneous imaginary power of Euclidean length has isotropic Mihlin bound
`(|s| + d) ^ d` in dimension `d`, on every complex normed fibre and at every Steinhaus
exponent `p ≥ 1`. The supremum norm is used for the Mihlin weights. -/
theorem mihlinBound_normCpow_mul_I (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    MihlinBound p (fun ξ : EuclideanSpace ℝ ι ↦
      normCpow (s * I) ξ • ContinuousLinearMap.id ℂ X)
      ((‖s‖₊ + Fintype.card ι) ^ Fintype.card ι) := by
  simpa only [zero_add, ← normCpow_eq_norm_sq_cpow] using
    mihlinBound_add_norm_sq_cpow_mul_I X (ι := ι) (a := 0) le_rfl hp s

end TauCeti
