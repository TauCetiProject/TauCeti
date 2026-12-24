/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import Mathlib.MeasureTheory.Function.AlmostCompactRange
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Uniform boundedness in probability

The predicate `TauCeti.IsBoundedInProbabilityAlong` with filter `⊤` bounds the tails
uniformly over the entire family. For a sequence of measurable random vectors on finite
measure spaces, eventual boundedness in probability already gives this uniform bound.
Consequently, a sequence converging in measure to a random vector is uniformly bounded in
probability. A uniform positive finite moment bound gives the same conclusion by Markov's
inequality, without requiring the measures to be finite.

These criteria apply in particular to partial sums of random series. They impose neither
independence nor symmetry, and the targets may be incomplete seminormed groups.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 40–43.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory.AEStronglyMeasurable

/-- Repeating one random vector on a finite measure space gives a family bounded in
probability along every filter. No completeness of the target is required. -/
theorem isBoundedInProbabilityAlong_const {Ω E ι : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) (l : Filter ι) :
    TauCeti.IsBoundedInProbabilityAlong (fun _ : ι ↦ μ) (fun _ ↦ X) l := by
  apply TauCeti.isBoundedInProbabilityAlong_iff.2
  intro ε hε
  obtain ⟨K, hK, hεK⟩ := hX.norm.exists_isCompact_measureReal_preimage_compl_le μ hε
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hR, .of_forall fun _ ↦ ?_⟩
  refine (measureReal_mono ?_).trans hεK.le
  intro ω hω hmem
  have hnorm := hbound _ hmem
  simp only [Real.norm_eq_abs, abs_norm] at hnorm
  exact (not_lt_of_ge hnorm) hω

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

/-- For a sequence on finite measure spaces, eventual boundedness in probability is
equivalent to boundedness uniformly over all indices. The sample spaces may vary. -/
theorem isBoundedInProbabilityAlong_top_iff_atTop {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {E : Type*} [SeminormedAddCommGroup E] {X : ∀ n, Ω n → E}
    (hX : ∀ n, AEStronglyMeasurable (X n) (μ n)) :
    IsBoundedInProbabilityAlong μ X ⊤ ↔ IsBoundedInProbabilityAlong μ X atTop := by
  classical
  refine ⟨fun h ↦ h.mono_left le_top, fun h ↦ ?_⟩
  rw [isBoundedInProbabilityAlong_iff] at h ⊢
  intro ε hε
  obtain ⟨C, hC, htail⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have hsingle (n : ℕ) : ∃ R > 0, (μ n).real {ω | R < ‖X n ω‖} ≤ ε := by
    obtain ⟨R, hR, hbound⟩ := isBoundedInProbabilityAlong_iff.1
      ((hX n).isBoundedInProbabilityAlong_const (pure ())) ε hε
    exact ⟨R, hR, by simpa using hbound⟩
  choose R hR hbound using hsingle
  refine ⟨C + ∑ n ∈ Finset.range N, R n, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg hC (Finset.sum_nonneg fun n _ ↦ (hR n).le)
  · apply Filter.Eventually.of_forall
    intro n
    by_cases hn : N ≤ n
    · refine (measureReal_mono ?_).trans (hN n hn)
      intro ω hω
      exact lt_of_le_of_lt (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ (hR i).le)) hω
    · have hRn : R n ≤ C + ∑ i ∈ Finset.range N, R i := by
        have := Finset.single_le_sum (fun i _ ↦ (hR i).le)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
        linarith
      exact (measureReal_mono fun ω hω ↦ hRn.trans_lt hω).trans (hbound n)

/-- An eventual bound on a positive finite moment norm bounds a family in probability.
Taking the filter to be `⊤` gives uniform boundedness over arbitrary index sets.
Neither measurability assumptions nor finiteness of the measures are needed. -/
theorem isBoundedInProbabilityAlong_of_eLpNorm_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {E : Type*}
    [SeminormedAddCommGroup E] {X : ∀ i, Ω i → E} {l : Filter ι} {p C : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hC : C ≠ ∞)
    (h : ∀ᶠ i in l, eLpNorm (X i) p (μ i) ≤ C) :
    IsBoundedInProbabilityAlong μ X l := by
  apply isBoundedInProbabilityAlong_iff.2
  intro ε hε
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (c := C ^ p.toReal) (by finiteness) (ENNReal.toReal_pos hp hp')).comp
      ENNReal.tendsto_inv_nat_nhds_zero
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_le_const (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n, by exact_mod_cast (zero_lt_one.trans_le hn), ?_⟩
  filter_upwards [h] with i hi
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc
    μ i {ω | (n : ℝ) < ‖X i ω‖} ≤ μ i {ω | (n : ℝ≥0∞) ≤ ‖X i ω‖ₑ} := by
      apply measure_mono
      intro ω hω
      simpa only [Set.mem_ofPred_eq, ofReal_norm, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hω.le
    _ ≤ (n : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm (X i) p (μ i) ^ p.toReal :=
      meas_ge_le_mul_pow_eLpNorm_eNorm (μ i) hp hp'
        (by norm_cast; omega) (by simp)
    _ ≤ C ^ p.toReal * (n : ℝ≥0∞)⁻¹ ^ p.toReal := by
      rw [mul_comm]
      gcongr
    _ ≤ ENNReal.ofReal ε := hsmall

end TauCeti

namespace MeasureTheory.TendstoInMeasure

/-- A sequence converging in measure on a finite measure space is bounded in probability
uniformly over the whole sequence, including its initial terms. The limit may be random. -/
theorem isBoundedInProbabilityAlong_top {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → E} {S : Ω → E} (hc : TendstoInMeasure μ X atTop S)
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) :
    TauCeti.IsBoundedInProbabilityAlong (fun _ : ℕ ↦ μ) X ⊤ := by
  apply (TauCeti.isBoundedInProbabilityAlong_top_iff_atTop hX).2
  have hS := hc.aestronglyMeasurable hX
  have herr : TauCeti.TendstoInProbability (fun _ : ℕ ↦ μ)
      (fun n ω ↦ X n ω - S ω) atTop 0 := by
    simpa only [TauCeti.tendstoInProbability_iff_dist, dist_zero_right] using
      (tendstoInMeasure_iff_norm.1 hc)
  simpa only [sub_add_cancel] using herr.isBoundedInProbabilityAlong.add
    (hS.isBoundedInProbabilityAlong_const atTop)

end MeasureTheory.TendstoInMeasure
