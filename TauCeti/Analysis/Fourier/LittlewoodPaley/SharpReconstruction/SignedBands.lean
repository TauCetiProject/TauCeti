/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Line
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.DyadicBlock
public import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily
import TauCeti.Analysis.Normed.Operator.Dense.Range

/-!
# Unconditional reconstruction from signed dyadic intervals

Given a Hilbert transform bound `C` and a complex cube bound `B` at `1 < p < ∞`,
both systems of sharp dyadic intervals reconstruct every Bochner `Lᵖ` input,
with convergence over arbitrary finite sets. On complex UMD spaces,
`cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top` supplies both bounds.

The homogeneous system has separate positive and negative bands at every scale.
The inhomogeneous system uses the fibres of `dyadicBlockIndex`, so its zero block
collects both signs at all negative scales into the interval `(-1, 1)`.

The two finite Steinhaus estimates in `TauCeti.Analysis.Fourier.LittlewoodPaley.Line`
bound every homogeneous partial projection by `(18 C B)²`. A compact set of frequencies
away from zero meets only finitely many bands. This gives density of finite sums of
ranges, and hence unconditionality. Grouping the low bands then gives the second system.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3, especially Theorem 5.3.24.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} {B C : ℝ≥0}

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- **Homogeneous signed dyadic decomposition.** The band operators reconstruct every
input unconditionally. Each operator has norm at most the Hilbert bound, and every
finite partial projection has norm at most `(18 C B)²`. -/
theorem exists_dyadicLineBandProjectionFamily
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p) :
    ∃ D : ProjectionFamily (Bool × ℤ) ℂ (Lp X (ENNReal.ofReal p) (volume : Measure ℝ)),
      (∀ b, ‖D.component b‖ ≤ C) ∧
      (∀ b (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (ENNReal.ofReal p) volume),
        (D.component b (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
          𝓕⁻ ((dyadicLineBand b).indicator a)) ∧
      (∀ s, ‖D.partialSum s‖ ≤ (18 * (C : ℝ) * B) ^ 2) ∧ D.Unconditional := by
  obtain ⟨D, hnorm, hD⟩ := exists_projectionFamily_of_fourierMultiplierBound_indicator
    (C := fun _ ↦ C) ENNReal.ofReal_ne_top pairwise_disjoint_dyadicLineBand.aedisjoint
    (fun b ↦ h.indicator_ordConnected_id Fact.out (ordConnected_dyadicLineBand b))
  have hd := D.dense_finiteSumsOfRanges_of_fourier (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top (fun b ↦ (isOpen_dyadicLineBand b).measurableSet.nullMeasurableSet)
    pairwise_disjoint_dyadicLineBand.aedisjoint hD (fun _ hc ↦ hc.exists_finset_dyadicLineBand)
  have hbound (s) : ‖D.partialSum s‖ ≤ (18 * (C : ℝ) * B) ^ 2 := by
    refine (D.partialSum s).opNorm_le_of_denseRange
      (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top) (by positivity) fun a ↦ ?_
    have ha := fourierInvLpDomain.integrable a
    have hap := fourierInvLpDomain.memLp a
    have hsum := h.eLpNorm_sum_fourierInv_dyadicLineBand_le hB hp s ha hap
    have hcoe := Lp.coeFn_finsetSum s (fun i ↦ D.component i (hap.toLp _))
    rw [D.partialSum_apply, fourierInvLpDomain.toLp_def]
    simpa only [NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat] using
      Lp.norm_le_mul_norm_of_eLpNorm_le
        (hcoe.trans (eventuallyEq_sum fun i _ ↦ hD i a ha hap)) hap.coeFn_toLp hsum
  exact ⟨D, hnorm, hD, hbound, D.unconditional_of_dense_of_bound hd hbound⟩

/-- Each homogeneous signed band belongs to one inhomogeneous block. Both signs
at every negative scale belong to the zero block. -/
theorem dyadicBlockIndex_of_mem_dyadicLineBand {ξ : ℝ} {b : Bool × ℤ}
    (h : ξ ∈ dyadicLineBand b) :
    dyadicBlockIndex ξ = if b.2 < 0 then 0 else if b.1 then b.2 + 1 else -(b.2 + 1) := by
  rcases b with ⟨s, k⟩
  by_cases hk : k < 0
  · have hsmall : (2 : ℝ) ^ (k + 1) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show k + 1 ≤ 0 by omega)
    have hξ := (abs_mem_Ioo_of_mem_dyadicLineBand h).2.trans_le hsmall
    simp [hk, hξ]
  · lift k to ℕ using le_of_not_gt hk
    simp only [mem_dyadicLineBand, ← Nat.cast_add_one, zpow_natCast] at h
    cases s <;> simp only [hk, Bool.false_eq_true, ↓reduceIte,
      dyadicBlockIndex_eq_natCast_add_one_iff, dyadicBlockIndex_eq_neg_natCast_add_one_iff] at h ⊢
    all_goals exact Ioo_subset_Ico_self h

/-- Apart from endpoints, the nonzero inhomogeneous block with index `j` is the
signed band of scale `|j| - 1` on the half-line determined by the sign of `j`. -/
theorem fiber_dyadicBlockIndex_ae_eq_dyadicLineBand {j : ℤ} (hj : j ≠ 0) :
    {ξ | dyadicBlockIndex ξ = j} =ᵐ[volume] dyadicLineBand (decide (0 < j), |j| - 1) := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_existsUnique_mem_dyadicLineBand] with ξ hξ
  obtain ⟨⟨s, k⟩, hb, hu⟩ := hξ
  rw [mem_ofPred, dyadicBlockIndex_of_mem_dyadicLineBand hb]
  have he (b) : ξ ∈ dyadicLineBand b ↔ b = (s, k) :=
    ⟨hu b, fun h ↦ h.symm ▸ hb⟩
  refine Iff.trans ?_ (he _).symm
  rw [Prod.mk.injEq, abs_eq_max_neg]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> split_ifs <;> omega

/-- **Inhomogeneous signed dyadic decomposition.** The low interval and both signs
at nonnegative scales form an unconditional decomposition on the whole Bochner space.
The index convention agrees with the signed dyadic block multipliers on the circle. -/
theorem exists_dyadicBlockIndexProjectionFamily
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p) :
    ∃ P : ProjectionFamily ℤ ℂ (Lp X (ENNReal.ofReal p) (volume : Measure ℝ)),
      (∀ j, ‖P.component j‖ ≤ C) ∧
      (∀ j (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (ENNReal.ofReal p) volume),
        (P.component j (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
          𝓕⁻ ({ξ | dyadicBlockIndex ξ = j}.indicator a)) ∧ P.Unconditional := by
  have hd : Pairwise (Disjoint on fun j ↦ {ξ | dyadicBlockIndex ξ = j}) :=
    pairwise_disjoint_fiber dyadicBlockIndex
  obtain ⟨P, hnorm, hP⟩ := exists_projectionFamily_of_fourierMultiplierBound_indicator
    (C := fun _ ↦ C) ENNReal.ofReal_ne_top hd.aedisjoint
    (fun j ↦ h.indicator_ordConnected_id Fact.out (ordConnected_fiber_dyadicBlockIndex j))
  obtain ⟨D, -, hD, -, hu⟩ := exists_dyadicLineBandProjectionFamily h hB hp
  refine ⟨P, hnorm, hP, hu.coarsen
    (fun b ↦ if b.2 < 0 then 0 else if b.1 then b.2 + 1 else -(b.2 + 1)) ?_⟩
  intro b x
  exact ContinuousLinearMap.apply_apply_eq_of_fourier_indicator _ _ ENNReal.ofReal_ne_top
    (isOpen_dyadicLineBand b).measurableSet.nullMeasurableSet
    (.of_forall fun _ hξ ↦ dyadicBlockIndex_of_mem_dyadicLineBand hξ) (hP _) (hD b) x

end TauCeti
