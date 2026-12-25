/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Glue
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

As an example of gluing pieces on the Whitney cubes, the symbol on the line equal to `1` on
`[1, 2)` and to `|ξ| ^ i / 2` elsewhere jumps at the endpoints of `[1, 2)`; its supremum is `1`
and its weighted derivative `ξ m'(ξ)` has modulus `1 / 2` off `[1, 2)`, so it has Mihlin bound
`3 / 2` (`TauCeti.mihlinBound_ite_mem_Ico_one_two_normCpow_I`).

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

/-- On the line, a point of an open Whitney cube lies in `[1, 2)` exactly when the cube is
`[1, 2)` itself, the cube of scale `1` and shape `3`. -/
private theorem mem_Ico_one_two_iff_of_mem_interior {k : ℤ} {s : Fin 1 → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) {η : EuclideanSpace ℝ (Fin 1)}
    (hη : WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    η 0 ∈ Ico (1 : ℝ) 2 ↔ k = 0 ∧ s = fun _ ↦ 3 := by
  constructor
  · intro h
    have hmem : WithLp.ofLp η ∈
        dyadicCube 0 (dyadicWhitneyPosition fun _ : Fin 1 ↦ (3 : Fin 4)) := by
      refine mem_dyadicCube_whitneyPosition.mpr fun i ↦ ?_
      obtain rfl := Subsingleton.elim i 0
      norm_num
      exact h
    obtain ⟨h1, h2⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition
      (mem_dyadicWhitneyShapes.mpr ⟨0, Or.inr rfl⟩) hs hmem (interior_subset hη)
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    have h := div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition (i := 0) hη
    norm_num at h
    exact Ioo_subset_Ico_self h

/-- On the line, the weighted mixed derivatives of `|ξ| ^ i / 2` are bounded by `1 / 2`, which
is at most `1` at order zero. -/
private theorem norm_pow_mul_norm_addNormSqCpowMixedDeriv_I_div_two_le (A : Finset (Fin 1))
    (η : EuclideanSpace ℝ (Fin 1)) :
    ‖WithLp.ofLp η‖ ^ A.card * ‖addNormSqCpowMixedDeriv 0 Complex.I A η / 2‖ ≤
      ((if A = ∅ then 1 else 1 / 2 : ℝ≥0) : ℝ) := by
  have hw : ‖WithLp.ofLp η‖ ^ A.card ≤ ‖η‖ ^ A.card :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_ofLp_le η) _
  have hb := norm_pow_mul_norm_addNormSqCpowMixedDeriv_mul_I_le (ι := Fin 1) le_rfl 1 A η
  simp only [Complex.ofReal_one, one_mul] at hb
  have hb' : ‖WithLp.ofLp η‖ ^ A.card * ‖addNormSqCpowMixedDeriv 0 Complex.I A η / 2‖ ≤
      (∏ j ∈ Finset.range A.card, ‖Complex.I - 2 * j‖) / 2 := by
    rw [norm_div, Complex.norm_ofNat, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hb) zero_le_two
  refine hb'.trans ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · norm_num
  · have hcard : A.card = 1 :=
      le_antisymm (by simpa using A.card_le_univ) (Finset.card_pos.mpr hA)
    simp [hcard, hA.ne_empty]

/-- On the line, the symbol equal to `1` on `[1, 2)` and to `|ξ| ^ i / 2` elsewhere has Mihlin bound
`3 / 2` on every complex normed space, for every `1 ≤ p`. The two scalar pieces are glued
across the jumps at `1` and `2`: the supremum of the symbol is `1` and its weighted derivative
`ξ m'(ξ)` has modulus `1 / 2` off `[1, 2)` and vanishes on `(1, 2)`. -/
theorem mihlinBound_ite_mem_Ico_one_two_normCpow_I (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p : ℝ} (hp : 1 ≤ p) :
    MihlinBound p (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      (if ξ 0 ∈ Ico (1 : ℝ) 2 then 1 else normCpow Complex.I ξ / 2) •
        ContinuousLinearMap.id ℂ X) (3 / 2) := by
  -- The pieces: constant on `[1, 2)`, the closed-form derivatives of `|ξ| ^ i / 2` elsewhere.
  let D : ℤ → (Fin 1 → Fin 4) → Finset (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun k s A ξ ↦ if k = 0 ∧ s = fun _ ↦ 3 then (if A = ∅ then 1 else 0)
      else addNormSqCpowMixedDeriv 0 Complex.I A ξ / 2
  have hpos : ∀ k s, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) → 0 < 0 + ‖η‖ ^ 2 := by
    intro k s η hη
    have h0 : η 0 ≠ 0 := apply_ne_zero_of_mem_interior_dyadicCube hη 0
    have : η ≠ 0 := fun h ↦ h0 (by simp [h])
    positivity
  have hDm : ∀ k, ∀ s ∈ dyadicWhitneyShapes, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        D k s ∅ η = if η 0 ∈ Ico (1 : ℝ) 2 then 1 else normCpow Complex.I η / 2 := by
    intro k s hs η hη
    simp only [D, mem_Ico_one_two_iff_of_mem_interior hs hη, addNormSqCpowMixedDeriv_zero_empty,
      ↓reduceIte]
  have hDc : ∀ k s, ∀ η : EuclideanSpace ℝ (Fin 1),
      WithLp.ofLp η ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) →
        ∀ A, ContinuousAt (D k s A) η := by
    intro k s η hη A
    by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · simp only [D, hks, and_self, ↓reduceIte]
      exact continuousAt_const
    · simp only [D, hks, ↓reduceIte]
      exact (continuousAt_addNormSqCpowMixedDeriv _ A (hpos k s η hη)).div_const 2
  have hC : ∑ A : Finset (Fin 1), (if A = ∅ then (1 : ℝ≥0) else 1 / 2) = 3 / 2 := by
    have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    norm_num
  rw [← hC]
  refine mihlinBound_smul_id_of_forall_mem_interior X hp (cuts := fun _ _ _ ↦ ∅) (D := D)
    (fun k s hs ↦ ?_) (fun k s hs η hη _ ↦ hDm k s hs η hη)
    (fun k s _ η hη _ ↦ hDc k s η hη) (fun k s _ η hη _ A i hi ↦ ?_)
    (fun k s _ η _ _ A ↦ ?_)
  · exact fun η hη ↦ ((hDc k s η hη ∅).continuousWithinAt).congr
      (fun ζ hζ ↦ (hDm k s hs ζ hζ).symm) (hDm k s hs η hη).symm
  · by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · simp only [D, hks, and_self, (Finset.insert_nonempty i A).ne_empty, ↓reduceIte]
      exact hasDerivAt_const _ _
    · simp only [D, hks, ↓reduceIte]
      exact (hasDerivAt_addNormSqCpowMixedDeriv _ hi (hpos k s η hη)).div_const 2
  · by_cases hks : k = 0 ∧ s = fun _ ↦ 3
    · by_cases hA : A = ∅ <;> simp [D, hks, hA]
    · simpa only [D, hks, ↓reduceIte] using
        norm_pow_mul_norm_addNormSqCpowMixedDeriv_I_div_two_le A η

end TauCeti
