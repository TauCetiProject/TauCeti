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

On a complex UMD space both systems of sharp dyadic intervals reconstruct every
Bochner `Lᵖ` input for `1 < p < ∞`, with convergence over arbitrary finite sets.
The homogeneous system has separate positive and negative bands at every scale.
The inhomogeneous system uses the fibres of `dyadicBlockIndex`, so its zero block
collects both signs at all negative scales into the interval `(-1, 1)`.

The two finite Steinhaus estimates in `TauCeti.Analysis.Fourier.LittlewoodPaley.Line`
bound every homogeneous partial projection by `(18 h β)²`. A compact set of frequencies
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

/-- Each signed band is an interval, including on the negative half-line. -/
theorem ordConnected_dyadicLineBand (b : Bool × ℤ) : (dyadicLineBand b).OrdConnected := by
  have he : dyadicLineBand b = (fun x : ℝ ↦ if b.1 then x else -x) ⁻¹'
      Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by ext; simp
  rw [he]
  by_cases hs : b.1 = true <;> simp only [hs, ↓reduceIte]
  · exact ordConnected_Ioo.preimage_mono monotone_id
  · exact ordConnected_Ioo.preimage_anti (f := fun x : ℝ ↦ -x) (fun _ _ h ↦ neg_le_neg h)

/-- The absolute frequency of a point in a signed band lies strictly between
the two dyadic radii of that scale. -/
theorem abs_mem_Ioo_of_mem_dyadicLineBand {ξ : ℝ} {b : Bool × ℤ} (h : ξ ∈ dyadicLineBand b) :
    |ξ| ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by
  rw [mem_dyadicLineBand] at h
  have hpos : 0 < (2 : ℝ) ^ b.2 := by positivity
  split at h
  · rwa [abs_of_pos (hpos.trans h.1)]
  · rwa [abs_of_neg (neg_pos.mp (hpos.trans h.1))]

/-- Finitely many signed bands cover almost all of a compact set avoiding zero.
Only dyadic endpoints can be missed. -/
theorem _root_.IsCompact.exists_finset_dyadicLineBand {K : Set ℝ} (hc : IsCompact K) (h0 : 0 ∉ K) :
    ∃ s : Finset (Bool × ℤ), ∀ᵐ ξ, ξ ∈ K → ∃ b ∈ s, ξ ∈ dyadicLineBand b := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨∅, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hK continuous_abs.continuousOn
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hK continuous_abs.continuousOn
  have hpos : ∀ z ∈ K, 0 < |z| := fun z hz ↦ abs_pos.mpr (ne_of_mem_of_not_mem hz h0)
  obtain ⟨l, hl⟩ := exists_mem_Ico_zpow (hpos x hx) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨u, hu⟩ := exists_mem_Ico_zpow (hpos y hy) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨Finset.univ ×ˢ Finset.Icc l u, ?_⟩
  filter_upwards [ae_existsUnique_mem_dyadicLineBand] with ξ hξ
  intro hk
  obtain ⟨b, hb, -⟩ := hξ
  have ha := abs_mem_Ioo_of_mem_dyadicLineBand hb
  have hmono := zpow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)
  have hlo := hmono.lt_iff_lt.mp ((hl.1.trans (hmin hk)).trans_lt ha.2)
  have hhi := hmono.lt_iff_lt.mp ((ha.1.trans_le (hmax hk)).trans hu.2)
  exact ⟨b, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (by omega)⟩, hb⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} {B C : ℝ≥0}

/-- A finite projection onto any selection of signed bands costs at most the product
of the analysis and synthesis constants, independently of the number of bands. -/
theorem FourierMultiplierBound.eLpNorm_sum_fourierInv_dyadicLineBand_le
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    (s : Finset (Bool × ℤ)) {a : ℝ → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) (ENNReal.ofReal p) volume) :
    eLpNorm (∑ b ∈ s, 𝓕⁻ ((dyadicLineBand b).indicator a)) (.ofReal p) volume ≤
      ((18 * C * B) ^ 2 : ℝ≥0) * eLpNorm (𝓕⁻ a) (.ofReal p) volume := by
  let b : Fin s.card → Bool × ℤ := fun i ↦ s.equivFin.symm i
  have hb : Injective b := Subtype.val_injective.comp s.equivFin.symm.injective
  let g (i : Fin s.card) := (dyadicLineBand (b i)).indicator a
  have hi (i) : Integrable (g i) := ha.indicator (isOpen_dyadicLineBand _).measurableSet
  have hs (i) : ∀ᵐ ξ, ξ ∉ dyadicLineBand (b i) → g i ξ = 0 :=
    .of_forall fun _ hξ ↦ indicator_of_notMem hξ _
  have hm (i) : MemLp (𝓕⁻ (g i)) (.ofReal p) := by
    have hproj := h.indicator_ordConnected_id (ENNReal.one_le_ofReal.mpr hp.le)
      (ordConnected_dyadicLineBand (b i))
    have he : (fun ξ ↦ ((dyadicLineBand (b i)).indicator
        (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ) (a ξ)) = g i := by
      funext ξ
      by_cases hξ : ξ ∈ dyadicLineBand (b i) <;> simp [g, hξ]
    exact he ▸ (hproj.memLp_and_eLpNorm_le ha hap).1
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_dyadicLineBand hB hp hb hi hs hm
  have hu := h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp.le hb ha hap
  have he : (∑ i, 𝓕⁻ (g i)) = ∑ j ∈ s, 𝓕⁻ ((dyadicLineBand j).indicator a) :=
    (s.equivFin.symm.sum_comp (fun j : s ↦ 𝓕⁻ ((dyadicLineBand j.val).indicator a))).trans
      (s.sum_coe_sort fun j ↦ 𝓕⁻ ((dyadicLineBand j).indicator a))
  rw [← he, Finset.sum_fn, sq, ENNReal.coe_mul, mul_assoc]
  exact hl.trans (mul_le_mul_right hu _)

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
    rw [D.partialSum_apply, fourierInvLpDomain.toLp_def, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_finsetSum _ _).trans
        (eventuallyEq_sum fun i _ ↦ hD i a ha hap)), eLpNorm_congr_ae hap.coeFn_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_ofNat] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hap.eLpNorm_lt_top.ne) hsum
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

/-- Every fibre of the signed block index is an interval. -/
theorem ordConnected_fiber_dyadicBlockIndex (j : ℤ) :
    {ξ : ℝ | dyadicBlockIndex ξ = j}.OrdConnected := by
  match j with
  | 0 =>
    simp only [dyadicBlockIndex_eq_zero_iff, abs_lt]
    exact ordConnected_Ioo
  | .ofNat (n + 1) =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one,
      dyadicBlockIndex_eq_natCast_add_one_iff]
    exact ordConnected_Ico
  | .negSucc n =>
    simp only [Int.negSucc_eq, dyadicBlockIndex_eq_neg_natCast_add_one_iff]
    exact ordConnected_Ico.preimage_anti (f := fun x : ℝ ↦ -x) (fun _ _ h ↦ neg_le_neg h)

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
