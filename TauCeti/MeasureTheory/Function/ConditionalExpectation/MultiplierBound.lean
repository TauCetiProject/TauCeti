/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Nonsplitting
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Splitting
public import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Essential bounds for multipliers from test bounds

Let `m ≤ m₀` be σ-algebras on `Ω` and let `w : Ω → Y` be strongly measurable for the coarser
σ-algebra `m`. This file bounds `‖w‖` almost everywhere by testing the multiplication `d ↦ d • w`
against real functions `d`. These are the coefficient bounds of a predictable martingale transform
obtained by testing the transform on a process with a single difference, or on a process that is
constant in time.

*Tests on indicators.* If `‖1_A w‖_{p, ∞} ≤ K μ(A) ^ (1 / p)` for every `m`-measurable `A` of
finite measure, with `0 < p < ∞`, then `‖w‖ ≤ K` almost everywhere on the σ-finite part of `μ` on
`m`, the set `(μ.trim hm).sigmaFiniteSet`
(`TauCeti.MeasureTheory.ae_restrict_sigmaFiniteSet_eNorm_le_of_eLorentzNorm_indicator_le`). When
`μ.trim hm` is s-finite, every `m`-measurable subset of its complement has measure `0` or `∞`
(`MeasureTheory.measure_eq_zero_or_top_of_subset_compl_sigmaFiniteSet`), so these tests say
nothing there.

*Tests on mean-zero functions.* Let `m ≤ m' ≤ m₀` with `μ` σ-finite on `m`, and test against the
`m'`-measurable functions `d` with `|d| ≤ 1` and `E[d | m] = 0`, the differences of a martingale
passing from `m` to `m'`. Such a test says nothing about `w` on the part of `Ω` where `m'` adds no
sets to `m` modulo null sets, because every such `d` vanishes there
(`TauCeti.IsRelativeCondExp.ae_eq_restrict_of_isNonsplitting`). Let `N` be an `m`-measurable set
containing every `m`-measurable nonsplitting set up to a null set, for instance the essential union
of `TauCeti.exists_isNonsplitting_maximal`. Off `N` the test controls `w` pointwise:

* `TauCeti.MeasureTheory.ae_restrict_compl_eNorm_le_of_eLpNorm_smul_le`: if
  `‖d • w‖_p ≤ K ‖d‖_p` for every such `d`, with `p ≠ 0` (possibly `p = ∞`), then `‖w‖ ≤ K`
  almost everywhere off `N`.
* `TauCeti.MeasureTheory.ae_restrict_compl_eNorm_le_two_rpow_mul_of_eLorentzNorm_smul_le`: if
  `‖d • w‖_{p, ∞} ≤ K ‖d‖_p` for every such `d`, with `0 < p < ∞`, then `‖w‖ ≤ 2 ^ (1 / p) K`
  almost everywhere off `N`.

In both cases, if `‖w‖` exceeds some `c` on a set of positive measure outside `N`, that set is
split by `m'`, and `TauCeti.MeasureTheory.exists_difference_on_split` supplies a nonzero mean-zero
`d` supported where `‖w‖ > c`. Then `c ‖d‖ ≤ ‖d • w‖` pointwise, which together with the test
bound gives `c ≤ K`. In the weak-type case `d` takes two nearly constant absolute values, so
`‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}` for a prescribed `r > 1`, and letting `r` tend to `1` gives
the factor `2 ^ (1 / p)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.5, 3.5.10–3.5.12 (pp. 226–229).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω Y : Type*} {m m' m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup Y]

/-- **Tests on indicators bound a multiplier on the σ-finite part.** Let `m ≤ m₀`, and let `w` be
strongly `m`-measurable. If `‖1_A w‖_{p, ∞} ≤ K μ(A) ^ (1 / p)` for
every `m`-measurable set `A` of finite measure, where `0 < p < ∞`, then `‖w‖ ≤ K` almost
everywhere on the σ-finite part `(μ.trim hm).sigmaFiniteSet` of `μ` on `m`. -/
theorem ae_restrict_sigmaFiniteSet_eNorm_le_of_eLorentzNorm_indicator_le (hm : m ≤ m₀)
    {w : Ω → Y} (hw : StronglyMeasurable[m] w) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hptop : p ≠ ∞) {K : ℝ≥0∞}
    (htest : ∀ A, MeasurableSet[m] A → μ A ≠ ∞ →
      eLorentzNorm (A.indicator w) p ∞ μ ≤ K * μ A ^ (p⁻¹).toReal) :
    ∀ᵐ ω ∂μ.restrict (μ.trim hm).sigmaFiniteSet, ‖w ω‖ₑ ≤ K := by
  set S := (μ.trim hm).sigmaFiniteSet
  have hS : MeasurableSet[m] S := measurableSet_sigmaFiniteSet
  refine ae_le_of_forall_measure_setOf_lt_ne_zero fun c hc ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hctop
  · simp at hc
  lift c to NNReal using hctop
  -- `‖w‖ > c` on an `m`-measurable subset `A` of `S` of positive finite measure.
  have hB : MeasurableSet[m] {ω | (c : ℝ≥0∞) < ‖w ω‖ₑ} := measurableSet_lt measurable_const hw.eNorm
  have hpos : 0 < (μ.trim hm).restrict S {ω | (c : ℝ≥0∞) < ‖w ω‖ₑ} := by
    rw [Measure.restrict_apply hB, trim_measurableSet_eq hm (hB.inter hS),
      ← Measure.restrict_apply (hm _ hB)]
    exact pos_iff_ne_zero.2 hc
  obtain ⟨t, ht, htB, htpos, httop⟩ := Measure.exists_subset_measure_lt_top hB hpos
  set A := t ∩ S
  have hA : MeasurableSet[m] A := ht.inter hS
  have hμA : μ A = (μ.trim hm).restrict S t := by
    rw [Measure.restrict_apply ht, trim_measurableSet_eq hm hA]
  have hA0 : μ A ^ (p⁻¹).toReal ≠ 0 :=
    (ENNReal.rpow_pos (hμA ▸ htpos) (hμA ▸ httop.ne)).ne'
  have hAtop : μ A ^ (p⁻¹).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hμA ▸ httop.ne)
  refine (ENNReal.mul_le_mul_iff_left hA0 hAtop).1 ?_
  calc (c : ℝ≥0∞) * μ A ^ (p⁻¹).toReal
      = eLorentzNorm (A.indicator fun _ ↦ (c : ℝ)) p ∞ μ := by
        rw [eLorentzNorm_indicator_const_top (hm _ hA).nullMeasurableSet _ hp0 hptop,
          Real.eNorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ eLorentzNorm (A.indicator w) p ∞ μ := by
        refine eLorentzNorm_mono_eNorm_ae
          (aestronglyMeasurable_const.indicator (hm _ hA)) (Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω, indicator_of_mem hω, Real.eNorm_of_nonneg c.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
          exact (htB hω.1).le
        · simp [hω]
    _ ≤ K * μ A ^ (p⁻¹).toReal := htest A hA (hμA ▸ httop.ne)

variable [NormedSpace ℝ Y]

/-- A test function supported where `‖w‖ > c`, off a set `N` containing every nonsplitting set:
if `‖w‖ > c` on a set of positive measure outside `N`, then for every `r > 1` there is a nonzero
`m'`-measurable `d` with `|d| ≤ 1` and `E[d | m] = 0`, lying in every `Lᵖ`, with
`c ‖d‖ ≤ ‖d • w‖` pointwise and `‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}` for `0 < p < ∞`. -/
private theorem exists_test_of_measure_ne_zero (hmm' : m ≤ m') (hm' : m' ≤ m₀)
    [SigmaFinite (μ.trim (hmm'.trans hm'))] {N : Set Ω} (hNm : MeasurableSet[m] N)
    (hN : ∀ F, MeasurableSet[m] F → IsNonsplitting m m' μ F → μ (F \ N) = 0) {w : Ω → Y}
    (hw : StronglyMeasurable[m] w) {c : ℝ≥0∞} (hc : μ ({ω | c < ‖w ω‖ₑ} \ N) ≠ 0) {r : ℝ}
    (hr : 1 < r) :
    ∃ d : Ω → ℝ, StronglyMeasurable[m'] d ∧ (∀ ω, |d ω| ≤ 1) ∧ Integrable d μ ∧
      μ[d | m] =ᵐ[μ] 0 ∧ ¬ d =ᵐ[μ] 0 ∧ (∀ p, MemLp d p μ) ∧
      (∀ ω, c * ‖d ω‖ₑ ≤ ‖d ω • w ω‖ₑ) ∧ ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
        eLpNorm d p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ := by
  have hF : MeasurableSet[m] {ω | c < ‖w ω‖ₑ} := measurableSet_lt measurable_const hw.eNorm
  obtain ⟨G, hGF, hG, hsplit⟩ := exists_subset_forall_not_ae_eq_of_measure_diff_ne_zero hN hNm hF hc
  obtain ⟨A, hAF, hA, hμA, d, hd, hd1, hdi, hdA, hd0, hdc, hdp⟩ :=
    exists_difference_on_split hmm' hm' (hF.diff hNm) hG hGF hsplit hr
  -- `d` is dominated by the indicator of `A`, a set of finite measure.
  have hdle (ω : Ω) : ‖d ω‖ ≤ ‖A.indicator (fun _ ↦ (1 : ℝ)) ω‖ := by
    by_cases hω : ω ∈ A
    · simpa [hω] using hd1 ω
    · simp [hω, hdA ω hω]
  refine ⟨d, hd, hd1, hdi, hdc, hd0, fun p ↦ ?_, fun ω ↦ ?_, hdp⟩
  · exact (memLp_indicator_const p ((hmm'.trans hm') A hA).nullMeasurableSet 1 (Or.inr hμA)).of_le
      (hd.mono hm').aestronglyMeasurable (Eventually.of_forall hdle)
  · by_cases hω : ω ∈ A
    · rw [eNorm_smul, mul_comm]
      gcongr
      exact (hAF hω).1.le
    · simp [hdA ω hω]

/-- Rewrites the measure of a level set under `μ.restrict Nᶜ` as a measure under `μ`. -/
private theorem restrict_compl_apply_setOf_lt {N : Set Ω} (hN : MeasurableSet N)
    (g : Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    μ.restrict Nᶜ {ω | c < g ω} = μ ({ω | c < g ω} \ N) := by
  rw [Measure.restrict_apply' hN.compl, sdiff_eq]

/-- **Strong tests bound a multiplier off the nonsplitting part.** Let `m ≤ m' ≤ m₀` with `μ`
σ-finite on `m`, let `N` be an `m`-measurable set containing every `m`-measurable nonsplitting set
up to a null set, and let `w` be strongly `m`-measurable. If `‖d • w‖_p ≤ K ‖d‖_p` for every
`m'`-measurable `d` with `|d| ≤ 1`, `d` integrable and `E[d | m] = 0`, where `p ≠ 0`, then
`‖w‖ ≤ K` almost everywhere off `N`. -/
theorem ae_restrict_compl_eNorm_le_of_eLpNorm_smul_le (hmm' : m ≤ m') (hm' : m' ≤ m₀)
    [SigmaFinite (μ.trim (hmm'.trans hm'))] {N : Set Ω} (hNm : MeasurableSet[m] N)
    (hN : ∀ F, MeasurableSet[m] F → IsNonsplitting m m' μ F → μ (F \ N) = 0) {w : Ω → Y}
    (hw : StronglyMeasurable[m] w) {p : ℝ≥0∞} (hp : p ≠ 0) {K : ℝ≥0∞}
    (htest : ∀ d : Ω → ℝ, StronglyMeasurable[m'] d → (∀ ω, |d ω| ≤ 1) → Integrable d μ →
      μ[d | m] =ᵐ[μ] 0 → eLpNorm (fun ω ↦ d ω • w ω) p μ ≤ K * eLpNorm d p μ) :
    ∀ᵐ ω ∂μ.restrict Nᶜ, ‖w ω‖ₑ ≤ K := by
  refine ae_le_of_forall_measure_setOf_lt_ne_zero fun c hc ↦ ?_
  rw [restrict_compl_apply_setOf_lt ((hmm'.trans hm') N hNm)] at hc
  obtain ⟨d, hd, hd1, hdi, hdc, hd0, hdp, hdw, -⟩ :=
    exists_test_of_measure_ne_zero hmm' hm' hNm hN hw hc one_lt_two
  have hdm : AEStronglyMeasurable d μ := (hd.mono hm').aestronglyMeasurable
  -- `c ‖d‖_p ≤ ‖d • w‖_p ≤ K ‖d‖_p`, and `‖d‖_p` is nonzero and finite.
  rcases eq_or_ne c ∞ with rfl | hctop
  · simp at hc
  lift c to NNReal using hctop
  have hle : (c : ℝ≥0∞) * eLpNorm d p μ ≤ K * eLpNorm d p μ := by
    calc (c : ℝ≥0∞) * eLpNorm d p μ = eLpNorm ((c : ℝ) • d) p μ := by
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ eLpNorm (fun ω ↦ d ω • w ω) p μ :=
          eLpNorm_mono_eNorm_ae (hdm.const_smul _) (Eventually.of_forall fun ω ↦ by
            simpa [eNorm_smul, Real.eNorm_of_nonneg c.coe_nonneg] using hdw ω)
      _ ≤ K * eLpNorm d p μ := htest d hd hd1 hdi hdc
  exact (ENNReal.mul_le_mul_iff_left (by rwa [Ne, eLpNorm_eq_zero_iff hp]) (hdp p).ne).1 hle

/-- **Weak-type tests bound a multiplier off the nonsplitting part.** Let `m ≤ m' ≤ m₀` with `μ`
σ-finite on `m`, let `N` be an `m`-measurable set containing every `m`-measurable nonsplitting set
up to a null set, and let `w` be strongly `m`-measurable. If `‖d • w‖_{p, ∞} ≤ K ‖d‖_p` for every
`m'`-measurable `d` with `|d| ≤ 1`, `d` integrable and `E[d | m] = 0`, where `0 < p < ∞`, then
`‖w‖ ≤ 2 ^ (1 / p) K` almost everywhere off `N`. -/
theorem ae_restrict_compl_eNorm_le_two_rpow_mul_of_eLorentzNorm_smul_le (hmm' : m ≤ m')
    (hm' : m' ≤ m₀) [SigmaFinite (μ.trim (hmm'.trans hm'))] {N : Set Ω}
    (hNm : MeasurableSet[m] N)
    (hN : ∀ F, MeasurableSet[m] F → IsNonsplitting m m' μ F → μ (F \ N) = 0) {w : Ω → Y}
    (hw : StronglyMeasurable[m] w) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {K : ℝ≥0∞}
    (htest : ∀ d : Ω → ℝ, StronglyMeasurable[m'] d → (∀ ω, |d ω| ≤ 1) → Integrable d μ →
      μ[d | m] =ᵐ[μ] 0 → eLorentzNorm (fun ω ↦ d ω • w ω) p ∞ μ ≤ K * eLpNorm d p μ) :
    ∀ᵐ ω ∂μ.restrict Nᶜ, ‖w ω‖ₑ ≤ 2 ^ (p⁻¹).toReal * K := by
  refine ae_le_of_forall_measure_setOf_lt_ne_zero fun c hc ↦ ?_
  rw [restrict_compl_apply_setOf_lt ((hmm'.trans hm') N hNm)] at hc
  rcases eq_or_ne c ∞ with rfl | hctop
  · simp at hc
  lift c to NNReal using hctop
  rcases eq_or_ne (2 ^ (p⁻¹).toReal * K) ∞ with hX | hX
  · rw [hX]; exact le_top
  -- For each `r > 1`, testing against the function `d` of `exists_test_of_measure_ne_zero` gives
  -- `c ≤ r 2 ^ (1 / p) K`; let `r` tend to `1`.
  have hr (r : ℝ) (hr : 1 < r) : (c : ℝ≥0∞) ≤ ENNReal.ofReal r * (2 ^ (p⁻¹).toReal * K) := by
    obtain ⟨d, hd, hd1, hdi, hdc, hd0, hdp, hdw, hdL⟩ :=
      exists_test_of_measure_ne_zero hmm' hm' hNm hN hw hc hr
    have hdm : AEStronglyMeasurable d μ := (hd.mono hm').aestronglyMeasurable
    have hL0 : eLorentzNorm d p ∞ μ ≠ 0 := fun h ↦ hd0 <| (eLpNorm_eq_zero_iff hp0).1 <|
      nonpos_iff_eq_zero.1 <| (hdL p hp0 hptop).trans_eq (by rw [h, mul_zero])
    have hLtop : eLorentzNorm d p ∞ μ ≠ ∞ := ((hdp p).memLorentz_top hp0 hptop).eLorentzNorm_ne_top
    refine (ENNReal.mul_le_mul_iff_left hL0 hLtop).1 ?_
    calc (c : ℝ≥0∞) * eLorentzNorm d p ∞ μ = eLorentzNorm ((c : ℝ) • d) p ∞ μ := by
          rw [eLorentzNorm_const_smul, Real.eNorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ eLorentzNorm (fun ω ↦ d ω • w ω) p ∞ μ :=
          eLorentzNorm_mono_eNorm_ae (hdm.const_smul _) (Eventually.of_forall fun ω ↦ by
            simpa [eNorm_smul, Real.eNorm_of_nonneg c.coe_nonneg] using hdw ω)
      _ ≤ K * eLpNorm d p μ := htest d hd hd1 hdi hdc
      _ ≤ K * (2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ) :=
          by gcongr; exact hdL p hp0 hptop
      _ = ENNReal.ofReal r * (2 ^ (p⁻¹).toReal * K) * eLorentzNorm d p ∞ μ := by ring
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r * (2 ^ (p⁻¹).toReal * K)) (𝓝[>] 1)
      (𝓝 (2 ^ (p⁻¹).toReal * K)) := by
    simpa using ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) (Or.inr hX)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hr)

end MeasureTheory

end TauCeti
