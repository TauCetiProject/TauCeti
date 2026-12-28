/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UnifTight
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Uniform tightness of `Lᵖ`-bounded martingales

Let `f` be an `Lᵖ`-bounded martingale on a cover with `1 ≤ p < ∞`, indexed by a directed order, and
let `m₀` be a σ-algebra contained in every level of the filtration on which the measure `μ` is
σ-finite. On an infinite measure space, `Lᵖ` boundedness alone does not stop the mass of a family of
functions from escaping to infinity. For `f` it does: for every `ε > 0` there is one set in `m₀` of
finite measure off which every `f i` has `Lᵖ` seminorm less than `ε`
(`TauCeti.MartingaleOnCover.exists_measurableSet_eLpNorm_indicator_compl_lt`). In particular the
family `f` is uniformly tight in `Lᵖ` (`TauCeti.MartingaleOnCover.unifTight`). On a filtration
indexed by `ℕ` with σ-finite levels, `m₀` can be the initial level. No uniform integrability is
assumed, and for `p = 1` it can fail.

The reason is that the integral of `‖f i‖ ^ p` over any fixed set of `m₀` increases with `i`. Choose
`i` for which the integral over the whole space is nearly maximal, and `s ∈ m₀` of finite measure
carrying nearly all of the integral of `‖f i‖ ^ p`. At a later index `l` the integral over `s` is at
least as large as at `i`, and the integral over the whole space is hardly larger, so little is left
for the complement of `s`. An arbitrary index `j` has a common successor `l` with `i`, and the
integral over the complement of `s` at `j` is at most the one at `l`.

The common σ-finite σ-algebra cannot be dropped: on the half-line, the averages of the indicator of
`(0, 1]` over the intervals `(0, k]` form an `L¹`-bounded martingale indexed by the negative
integers whose mass escapes to infinity (`TauCeti.eLpNorm_condExp_halfLineAtomFiltration_indicator`
in `TauCeti.Probability.Martingale.Convergence.HalfLine`).

For the relative conditional expectations of a single function in `Lᵖ`, over σ-algebras that need
not be nested, see `TauCeti.unifTight_of_isRelativeCondExp`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E ι : Type*} [Preorder ι] [IsDirectedOrder ι] {m₀ m : MeasurableSpace Ω}
  {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} {f : ι → Ω → E} {p C : ℝ≥0∞}

/-- **An `Lᵖ`-bounded martingale concentrates on a common set.** Let `f` be a martingale on a cover
indexed by a directed order, bounded in `Lᵖ` with `1 ≤ p < ∞`, and let the measure be σ-finite on a
σ-algebra `m₀` contained in every level of the filtration. For every `ε > 0` there is a single
`m₀`-measurable set of finite measure off which every `f i` has `Lᵖ` seminorm less than `ε`. -/
theorem exists_measurableSet_eLpNorm_indicator_compl_lt (hf : MartingaleOnCover f ℱ μ)
    (hm₀ : m₀ ≤ m) [SigmaFinite (μ.trim hm₀)] (hm₀ℱ : ∀ i, m₀ ≤ ℱ i) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hC : ∀ i, eLpNorm (f i) p μ ≤ C) (hC_top : C ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet[m₀] s ∧ μ s < ∞ ∧ ∀ i, eLpNorm (sᶜ.indicator (f i)) p μ < ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, @MeasurableSet.empty _ m₀, by simp, isEmptyElim⟩
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hmeas (i : ι) : AEStronglyMeasurable (f i) μ :=
    ((hf.stronglyAdapted i).mono (ℱ.le i)).aestronglyMeasurable
  -- Let `T s i` be the integral of `‖f i‖ ^ p` over `s`. For `s ∈ m₀` it increases with `i`.
  set T : Set Ω → ι → ℝ≥0∞ := fun s i ↦ eLpNorm (s.indicator (f i)) p μ ^ p.toReal with hT
  have hmono {s : Set Ω} (hs : MeasurableSet[m₀] s) {i j : ι} (hij : i ≤ j) : T s i ≤ T s j := by
    have : SigmaFinite (μ.trim (ℱ.le i)) := sigmaFiniteTrim_mono (ℱ.le i) (hm₀ℱ i)
    exact ENNReal.rpow_le_rpow
      (((hf.isRelativeCondExp hij).indicator (hm₀ℱ i _ hs)).eLpNorm_le hp) hr.le
  have hadd {s : Set Ω} (hs : MeasurableSet[m₀] s) (i : ι) : T s i + T sᶜ i = T univ i := by
    have hd : Disjoint (Function.support (s.indicator (f i)))
        (Function.support (sᶜ.indicator (f i))) :=
      disjoint_compl_right.mono support_indicator_subset support_indicator_subset
    simpa only [hT, indicator_self_add_compl, indicator_univ] using
      (hd.aedisjoint.eLpNorm_add_rpow hp₀ hp_top ((hmeas i).indicator (hm₀ _ hs))).symm
  have hbdd : ⨆ i, T univ i ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le hC_top) <| iSup_le fun i ↦ by
      simpa only [hT, indicator_univ] using ENNReal.rpow_le_rpow (hC i) hr.le
  -- Choose `i` with nearly maximal total integral, and `s ∈ m₀` with nearly all of it.
  set δ : ℝ≥0∞ := ε ^ p.toReal / 2
  have hδ : δ ≠ 0 := by simp [δ, hr, hε]
  obtain ⟨i, hi⟩ : ∃ i, ⨆ j, T univ j < T univ i + δ := by
    by_contra! h
    exact (ENNReal.lt_add_right hbdd hδ).not_ge ((ENNReal.iSup_add ..).trans_le (iSup_le h))
  obtain ⟨s, hs, hμs, hfs⟩ := ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
    ((hC i).trans_lt hC_top.lt_top)).exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim hm₀
    hp_top (ε := δ ^ p.toReal⁻¹) (by simp [hr, hδ])
  rw [ENNReal.lt_rpow_inv_iff hr] at hfs
  refine ⟨s, hs, hμs, fun j ↦ (ENNReal.rpow_lt_rpow_iff hr).1 ?_⟩
  -- Compare `j` with a common successor `l` of `i` and `j`.
  obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
  have hl : T s i + T sᶜ l < T s i + (T sᶜ i + δ) := calc
    T s i + T sᶜ l ≤ T s l + T sᶜ l := by gcongr; exact hmono hs hil
    _ = T univ l := hadd hs l
    _ ≤ ⨆ j, T univ j := le_iSup (T univ) l
    _ < T univ i + δ := hi
    _ = T s i + (T sᶜ i + δ) := by rw [← hadd hs i, add_assoc]
  calc T sᶜ j ≤ T sᶜ l := hmono hs.compl hjl
    _ < T sᶜ i + δ := lt_of_add_lt_add_left hl
    _ ≤ δ + δ := by gcongr
    _ = ε ^ p.toReal := ENNReal.add_halves _

/-- **`Lᵖ`-bounded martingales are uniformly tight.** Let `f` be a martingale on a cover indexed by
a directed order, bounded in `Lᵖ` with `1 ≤ p < ∞`, and let the measure be σ-finite on a σ-algebra
contained in every level of the filtration. Then the family `f` is uniformly tight in `Lᵖ`. -/
theorem unifTight (hf : MartingaleOnCover f ℱ μ) (hm₀ : m₀ ≤ m) [SigmaFinite (μ.trim hm₀)]
    (hm₀ℱ : ∀ i, m₀ ≤ ℱ i) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hC : ∀ i, eLpNorm (f i) p μ ≤ C)
    (hC_top : C ≠ ∞) : UnifTight f p μ := fun _ hε ↦
  have ⟨s, _, hμs, hs⟩ := hf.exists_measurableSet_eLpNorm_indicator_compl_lt hm₀ hm₀ℱ hp hp_top hC
    hC_top hε.ne'
  ⟨s, hμs.ne, fun i ↦ (hs i).le⟩

end TauCeti.MartingaleOnCover
