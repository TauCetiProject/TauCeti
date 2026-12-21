/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Probability.Martingale.AtomlessFiltration
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation

/-!
# Simple approximation on a normalized restriction with atomless levels

Let `f` be a Banach-valued martingale on a cover for a filtration `ℱ` indexed by `ℕ`, whose initial
level is σ-finite, on a nonzero space without atoms, with levels in `Lᵖ` up to a time `n`,
`1 ≤ p < ∞`. Up to time `n`, `f` is approximated within any `ε > 0` in `Lᵖ(μ)` by a process `g`
with the following properties
(`TauCeti.MartingaleOnCover.exists_simple_martingale_forall_noAtoms_trim_eLpNorm_sub_lt`). There
is an `ℱ 0`-measurable set `s` of positive finite measure off which every level of `g` vanishes,
each level of `g` takes finitely many values, and `g` is a martingale for the normalized
restriction `(μ s)⁻¹ • μ.restrict s`, a probability measure, and for a filtration on each level of
which this probability measure has no atoms. A zero initial value is preserved.

By Sierpiński's theorem (`MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq_trim`),
every set of a level without atoms contains sets of the same level of every smaller measure. Such
divisible levels can be refined by partitions into sets of equal mass, so this is the starting
point for approximating a martingale at finitely many times by a dyadic martingale, and then by a
finite binary (Paley–Walsh) martingale, on a set of positive finite measure. Binary models for the
normalized restriction are carried back to `s` and `μ` by `TauCeti.binaryModel_indicator_iff`, and
since `g` vanishes off `s`, its `Lᵖ(μ)` distance to the zero extension of such a model is
`(μ s) ^ (1 / p)` times its
distance in `Lᵖ` of the normalized restriction.

The set `s` comes from the approximation by a simple martingale for the restriction of `μ` to an
`ℱ 0`-set of finite measure (`TauCeti.MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt`),
and the atomless levels from adjoining information independent of the finitely many values of the
stopped martingale (`MeasureTheory.Martingale.exists_filtration_forall_noAtoms_trim`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.6,
  pp. 244–249.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}

/-- An approximation of a martingale on a cover by a simple martingale for the restriction of the
measure to an `ℱ 0`-set of positive finite measure. The set of finite measure given by
`TauCeti.MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt` may be null, in which case the
approximation vanishes almost everywhere and the zero martingale on another set does as well. -/
private theorem exists_simple_martingale_restrict_pos (hf : MartingaleOnCover f ℱ μ)
    [SigmaFinite (μ.trim (ℱ.le 0))] (hμ : μ ≠ 0) {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hL : ∀ j ≤ n, MemLp (f j) p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (G : Filtration ℕ m) (g : ℕ → Ω → E), MeasurableSet[ℱ 0] s ∧ 0 < μ s ∧
      μ s < ∞ ∧ Martingale g G (μ.restrict s) ∧
      (∀ j, (range (g j)).Finite ∧ ∀ ω ∉ s, g j ω = 0) ∧
      (∀ j ≤ n, eLpNorm (f j - g j) p μ < ε) ∧ (f 0 =ᵐ[μ] 0 → g 0 = 0) := by
  obtain ⟨s, G, g, hs, hμs, hgM, -, -, -, hg, hfg, hg0⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hp' hL hε
  rcases (zero_le : 0 ≤ μ s).lt_or_eq with hpos | hzero
  · exact ⟨s, G, g, hs, hpos, hμs, hgM, hg, hfg, hg0⟩
  -- The set `s` is null: every level of `g` vanishes almost everywhere, and the zero martingale
  -- on an `ℱ 0`-set of positive finite measure approximates `f` equally well.
  have hpos : 0 < μ.trim (ℱ.le 0) univ := by
    rw [trim_measurableSet_eq _ MeasurableSet.univ]
    exact Measure.measure_univ_pos.2 hμ
  obtain ⟨t, ht, -, htpos, httop⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ hpos
  rw [trim_measurableSet_eq _ ht] at htpos httop
  have hnull : ∀ᵐ ω ∂μ, ω ∉ s := measure_eq_zero_iff_ae_notMem.1 hzero.symm
  refine ⟨t, G, 0, ht, htpos, httop, martingale_zero (E := E) G _, fun j ↦ ⟨?_, fun _ _ ↦ rfl⟩,
    fun j hj ↦ (eLpNorm_congr_ae ?_).trans_lt (hfg j hj), fun _ ↦ rfl⟩
  · exact (finite_singleton (0 : E)).subset (range_subset_iff.2 fun _ ↦ rfl)
  · filter_upwards [hnull] with ω hω
    simp [(hg j).2 ω hω]

/-- **Simple approximation on a normalized restriction with atomless levels.** Let `f` be a
martingale on a cover for a filtration `ℱ` with σ-finite initial level, on a nonzero space without
atoms, whose levels up to time `n` lie in `Lᵖ`, `1 ≤ p < ∞`. Then for every `ε > 0` there are an
`ℱ 0`-measurable set `s` of positive finite measure, a filtration `G` and a martingale `g` for `G`
and the normalized restriction `(μ s)⁻¹ • μ.restrict s` such that this probability measure has no
atoms on any level of `G`, every level of `g` takes finitely many values and vanishes off `s`, and
`‖f j - g j‖_p < ε` in `Lᵖ(μ)` for `j ≤ n`. If `f 0 = 0` almost everywhere, then `g 0 = 0`. -/
theorem exists_simple_martingale_forall_noAtoms_trim_eLpNorm_sub_lt
    (hf : MartingaleOnCover f ℱ μ) [SigmaFinite (μ.trim (ℱ.le 0))] [NoAtoms μ] (hμ : μ ≠ 0)
    {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hL : ∀ j ≤ n, MemLp (f j) p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (G : Filtration ℕ m) (g : ℕ → Ω → E), MeasurableSet[ℱ 0] s ∧ 0 < μ s ∧
      μ s < ∞ ∧ Martingale g G ((μ s)⁻¹ • μ.restrict s) ∧
      (∀ j, NoAtoms (((μ s)⁻¹ • μ.restrict s).trim (G.le j))) ∧
      (∀ j, (range (g j)).Finite ∧ ∀ ω ∉ s, g j ω = 0) ∧
      (∀ j ≤ n, eLpNorm (f j - g j) p μ < ε) ∧ (f 0 =ᵐ[μ] 0 → g 0 = 0) := by
  obtain ⟨s, G, g, hs, hpos, hfin, hgM, hg, hfg, hg0⟩ :=
    hf.exists_simple_martingale_restrict_pos hμ hp hp' hL hε
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hfin.ne
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le 0)
  set ν := (μ s)⁻¹ • μ.restrict s
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne
  have : NoAtoms ν :=
    (Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict).noAtoms
  -- Scaling the measure by the finite constant `(μ s)⁻¹` preserves the martingale property.
  have hgν : Martingale g G ν := by
    have h := hgM.smul_measure ((μ s)⁻¹).toNNReal
    rwa [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hpos.ne')] at h
  obtain ⟨G', hG'M, hatom⟩ :=
    hgν.exists_filtration_forall_noAtoms_trim n fun j _ ↦ (hg j).1.countable
  refine ⟨s, G', fun j ↦ g (min j n), hs, hpos, hfin, hG'M, hatom, fun j ↦ hg _,
    fun j hj ↦ ?_, fun h ↦ ?_⟩
  · simpa only [min_eq_left hj] using hfg j hj
  · simpa only [Nat.zero_min] using hg0 h

end TauCeti.MartingaleOnCover
