/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound

/-!
# Completeness of Bochner measurable Fourier multipliers

A sequence of operator-norm Bochner measurable symbols which is Cauchy in multiplier norm
has a Bochner measurable limit, both in multiplier norm and almost everywhere in operator norm.
The limit has finite multiplier norm. Thus multiplier-norm limits remain representable by
operator-norm Bochner measurable symbols, with symbols identified almost everywhere.

The essential symbol estimate turns multiplier-norm Cauchy sequences into pointwise Cauchy
sequences outside one null set. The full inverse Fourier core estimate then passes to the limit
by dominated convergence and Fatou's lemma. The fibres need not be reflexive or separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {M : ℕ → V → X →L[ℂ] Y}

private theorem exists_ae_tendsto_of_multiplier_cauchy (hp : 1 ≤ p)
    (hM : ∀ n, AEStronglyMeasurable (M n) volume)
    (hfin : ∀ n, fourierMultiplierNorm p (M n) ≠ ∞)
    (hc : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      fourierMultiplierNorm p (M i - M j) ≤ ε) :
    ∃ m : V → X →L[ℂ] Y, StronglyMeasurable m ∧
      ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m ξ)) := by
  have hdiff (i j : ℕ) : fourierMultiplierNorm p (M i - M j) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin i, hfin j⟩)
      (fourierMultiplierNorm_sub_le hp _ _)
  have hnorm (i j : ℕ) : ∀ᵐ ξ ∂volume,
      ‖M i ξ - M j ξ‖ ≤ (fourierMultiplierNorm p (M i - M j)).toReal := by
    have hb := fourierMultiplierBound_norm_toNNReal (hdiff i j)
    obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hb.isFourierSymbol).1
    exact ae_norm_symbol_le_of_fourierInv_bound (zero_lt_one.trans_le hp).ne'
      ((memLp_top_of_bound ((hM i).sub (hM j)) B hB).locallyIntegrable le_top)
      (fun a ha hap _ ↦ (hb.memLp_and_eLpNorm_le ha hap).2)
  apply exists_stronglyMeasurable_limit_of_tendsto_ae hM
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hnorm i)] with ξ hξ
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hc ⟨ε / 2, (half_pos hε).le⟩ (half_pos hε)
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  rw [dist_eq_norm]
  have hhalf : (fourierMultiplierNorm p (M i - M j)).toReal ≤ ε / 2 := by
    exact_mod_cast ENNReal.toNNReal_mono ENNReal.coe_ne_top (hN i hi j hj)
  exact (hξ i j).trans_lt (hhalf.trans_lt (half_lt_self hε))

private theorem multiplier_cauchy_tail_bound (hp : p ≠ 0) {m : V → X →L[ℂ] Y}
    (hM : ∀ n, AEStronglyMeasurable (M n) volume) (hm : StronglyMeasurable m)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m ξ)))
    {N i : ℕ} {C : ℝ≥0}
    (hb : ∀ j ≥ N, FourierMultiplierBound p (M i - M j) C)
    (hB : ∀ j ≥ N, ∀ᵐ ξ ∂volume, ‖M i ξ - M j ξ‖ ≤ C) :
    FourierMultiplierBound p (M i - m) C := by
  have hl : ∀ᵐ ξ ∂volume, ∀ x,
      Tendsto (fun j ↦ (M i - M (j + N)) ξ x) atTop (𝓝 ((M i - m) ξ x)) := by
    filter_upwards [hlim] with ξ hξ x
    exact ((ContinuousLinearMap.apply ℂ Y x).continuous.tendsto _).comp
      (tendsto_const_nhds.sub (hξ.comp (tendsto_add_atTop_nat N)))
  have hbound : ∀ᵐ ξ ∂volume, ‖(M i - m) ξ‖ ≤ C := by
    filter_upwards [hlim, ae_all_iff.mpr fun j ↦ hB (j + N) (Nat.le_add_left N j)]
      with ξ hξ hξB
    exact le_of_tendsto (tendsto_const_nhds.sub
      (hξ.comp (tendsto_add_atTop_nat N))).norm
      (Eventually.of_forall hξB)
  have hsym : IsFourierSymbol volume (M i - m) :=
    isFourierSymbol_iff.mpr ⟨⟨C, hbound⟩, fun x ↦
      (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable
        ((hM i).sub hm.aestronglyMeasurable)⟩
  refine ⟨hsym, fun ha hap ↦ ?_⟩
  have hle := eLpNorm_fourierInv_clm_apply_le_of_ae_tendsto
    (fun j ↦ (isFourierSymbol_iff.mp
      (hb (j + N) (Nat.le_add_left N j)).isFourierSymbol).2)
    (fun j ↦ hB (j + N) (Nat.le_add_left N j)) hl ha
    (fun j ↦ ((hb (j + N) (Nat.le_add_left N j)).memLp_and_eLpNorm_le ha hap).2)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp).mpr
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hap.eLpNorm_lt_top)), hle⟩

/-- Sequential completeness of operator-norm Bochner measurable Fourier multiplier symbols.
Every multiplier-norm Cauchy sequence of finite-norm symbols has a strongly measurable
finite-norm limit. The same representatives converge almost everywhere in operator norm.
The statement includes the endpoint exponents one and infinity. -/
theorem exists_fourierMultiplierNorm_tendsto_of_cauchy (hp : 1 ≤ p)
    (hM : ∀ n, AEStronglyMeasurable (M n) volume)
    (hfin : ∀ n, fourierMultiplierNorm p (M n) ≠ ∞)
    (hc : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      fourierMultiplierNorm p (M i - M j) ≤ ε) :
    ∃ m : V → X →L[ℂ] Y, StronglyMeasurable m ∧ fourierMultiplierNorm p m ≠ ∞ ∧
      Tendsto (fun n ↦ fourierMultiplierNorm p (M n - m)) atTop (𝓝 0) ∧
      ∀ᵐ ξ ∂volume, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m ξ)) := by
  obtain ⟨m, hm, hlim⟩ := exists_ae_tendsto_of_multiplier_cauchy hp hM hfin hc
  have htail {C : ℝ≥0} {N : ℕ}
      (hN : ∀ i ≥ N, ∀ j ≥ N, fourierMultiplierNorm p (M i - M j) ≤ C)
      (i : ℕ) (hi : N ≤ i) : FourierMultiplierBound p (M i - m) C := by
    have hb (j : ℕ) (hj : N ≤ j) : FourierMultiplierBound p (M i - M j) C :=
      fourierMultiplierBound_iff_norm_le.mpr (hN i hi j hj)
    apply multiplier_cauchy_tail_bound (zero_lt_one.trans_le hp).ne' hM hm hlim hb
    intro j hj
    obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp (hb j hj).isFourierSymbol).1
    exact ae_norm_symbol_le_of_fourierInv_bound (zero_lt_one.trans_le hp).ne'
      ((memLp_top_of_bound ((hM i).sub (hM j)) B hB).locallyIntegrable le_top)
      (fun a ha hap _ ↦ ((hb j hj).memLp_and_eLpNorm_le ha hap).2)
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  have hf : fourierMultiplierNorm p m ≠ ∞ := by
    have h := (fourierMultiplierBound_norm_toNNReal (hfin N)).sub (htail hN N le_rfl) hp
    have heq : M N - (M N - m) = m := sub_sub_cancel _ _
    rw [heq] at h
    exact fourierMultiplierNorm_ne_top_iff.mpr ⟨_, h⟩
  refine ⟨m, hm, hf, ENNReal.tendsto_atTop_zero.mpr ?_, hlim⟩
  intro ε hε
  let C := (min ε 1).toNNReal
  have hC : (C : ℝ≥0∞) = min ε 1 := ENNReal.coe_toNNReal (ne_top_of_le_ne_top
    ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨K, hK⟩ := hc C (by exact_mod_cast (hC ▸ lt_min hε zero_lt_one))
  exact ⟨K, fun i hi ↦ (htail hK i hi).norm_le.trans (hC ▸ min_le_left _ _)⟩

end TauCeti
