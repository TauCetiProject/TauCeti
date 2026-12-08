/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Mean-zero functions on a splitting set

Let `m ≤ m' ≤ m₀` be σ-algebras on `Ω` such that `μ.trim m` is σ-finite, let `F` be measurable for
`m`, and let `G ⊆ F` be measurable for `m'`. If `G` agrees `μ`-almost everywhere with no
`m`-measurable set, then the finer σ-algebra `m'` genuinely splits `F`. This file produces a
quantitative witness of that splitting: a nonzero, `m'`-strongly measurable real function `d`,
bounded by `1` and vanishing outside an `m`-measurable subset of `F` of finite measure, whose
conditional expectation `E[d | m]` vanishes. Moreover, for any prescribed `r > 1`, `d` satisfies
the reverse weak-type inequality `‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}` simultaneously for every
`0 < p < ∞`.

Such a `d` is a martingale difference for a filtration passing from `m` to `m'`, localized to `F`.
Testing a weak-type estimate for an operator acting on martingale differences against these
functions bounds the operator's coefficient on `F` by `2 ^ (1 / p)` times the weak-type constant.

The construction takes `h = E[𝟙_G | m]`, which satisfies `0 ≤ h ≤ 1`. The set where `0 < h < 1`
has positive measure, since otherwise `G` would agree almost everywhere with `{h > 0}`. On an
`m`-measurable band of positive measure in which both `h` and `1 - h` vary by at most the factor
`r`, the function `d = 𝟙_G - h` takes two nearly constant absolute values, and
`TauCeti.eLpNorm_le_card_rpow_mul_eLorentzNorm_top` gives the norm comparison.

## Main results

* `TauCeti.MeasureTheory.exists_difference_on_split`: the mean-zero function on a splitting set.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.5, pp. 226–229.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m m' m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A set that agrees almost everywhere with no `m`-measurable set still does so after
intersection with a suitable `m`-measurable set of finite measure. -/
private lemma exists_measure_ne_top_inter_split (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {F G : Set Ω} (hF : MeasurableSet[m] F) (hGF : G ⊆ F)
    (hsplit : ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G) :
    ∃ S ⊆ F, MeasurableSet[m] S ∧ μ S ≠ ∞ ∧ ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G ∩ S := by
  by_contra! h
  set T : ℕ → Set Ω := fun n ↦ F ∩ spanningSets (μ.trim hm) n
  have hT (n : ℕ) : MeasurableSet[m] (T n) := hF.inter (measurableSet_spanningSets _ n)
  have hμT (n : ℕ) : μ (T n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  choose A hA hAG using fun n ↦ h (T n) inter_subset_left (hT n) (hμT n)
  have hG : G = ⋃ n, G ∩ T n := by
    rw [← inter_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ,
      inter_eq_left.2 hGF]
  exact hsplit (⋃ n, A n) (MeasurableSet.iUnion hA)
    (hG ▸ EventuallyEqSet.countable_iUnion hAG)

/-- If `G ⊆ S` with `S` measurable for `m` of finite measure, and `G` agrees almost everywhere
with no `m`-measurable set, then `0 < E[𝟙_G | m] < 1` on a subset of `S` of positive measure. -/
private lemma measure_inter_condExp_indicator_mem_Ioo_ne_zero (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {S G : Set Ω} (hS : MeasurableSet[m] S) (hμS : μ S ≠ ∞)
    (hG : MeasurableSet G) (hGS : G ⊆ S) (hsplit : ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G) :
    μ (S ∩ μ[G.indicator (1 : Ω → ℝ) | m] ⁻¹' Ioo 0 1) ≠ 0 := by
  set h := μ[G.indicator (1 : Ω → ℝ) | m]
  have hμG : μ G ≠ ∞ := ne_top_of_le_ne_top hμS (measure_mono hGS)
  have hGi : Integrable (G.indicator (1 : Ω → ℝ)) μ :=
    (integrable_indicator_iff hG).2 (integrableOn_const (C := (1 : ℝ)) hμG)
  have hSi : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_indicator_iff (hm S hS)).2 (integrableOn_const (C := (1 : ℝ)) hμS)
  have h0 : 0 ≤ᵐ[μ] h :=
    condExp_nonneg (Eventually.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one))
  have h1 : h ≤ᵐ[μ] S.indicator 1 := by
    have := condExp_mono (m := m) hGi hSi
      (Eventually.of_forall (indicator_le_indicator_of_subset hGS fun _ ↦ zero_le_one))
    rwa [condExp_of_stronglyMeasurable hm (stronglyMeasurable_one.indicator hS) hSi] at this
  intro hU
  set H := h ⁻¹' Ioi 0
  have hH : MeasurableSet[m] H := stronglyMeasurable_condExp.measurable measurableSet_Ioi
  -- Off a null set, `h` only takes the values `0` and `1`, so it is the indicator of `H`.
  have hhH : h =ᵐ[μ] H.indicator 1 := by
    filter_upwards [h0, h1, measure_eq_zero_iff_ae_notMem.1 hU] with x hx0 hx1 hxU
    by_cases hxH : 0 < h x
    · have hxS : x ∈ S := by
        by_contra hxS
        simp only [indicator_of_notMem hxS] at hx1
        linarith
      have hge : 1 ≤ h x := not_lt.1 fun hlt ↦ hxU ⟨hxS, hxH, hlt⟩
      simp only [indicator_of_mem hxS, Pi.one_apply] at hx1
      simp [H, le_antisymm hx1 hge]
    · simp [H, le_antisymm (not_lt.1 hxH) hx0]
  have hint (s : Set Ω) (hs : MeasurableSet[m] s) : μ.real (s ∩ G) = μ.real (s ∩ H) := by
    have := setIntegral_condExp hm hGi hs
    rw [setIntegral_congr_ae (hm s hs) (hhH.mono fun x hx _ ↦ hx),
      setIntegral_indicator (hm _ hH), setIntegral_indicator hG] at this
    simpa using this.symm
  have hμH : μ H ≠ ∞ := by
    refine ne_top_of_le_ne_top hμS (measure_mono_ae ?_)
    filter_upwards [h1] with x hx hxH
    by_contra hxS
    simp only [indicator_of_notMem hxS] at hx
    exact (lt_irrefl _ (hxH.trans_le hx))
  have hGH : μ (G \ H) = 0 := by
    rw [sdiff_eq, inter_comm, ← measureReal_eq_zero_iff (ne_top_of_le_ne_top hμG
      (measure_mono inter_subset_right)), hint _ hH.compl]
    simp
  have hHG : μ (H \ G) = 0 := by
    have hadd := measureReal_inter_add_sdiff (μ := μ) (s := H) hG hμH
    rw [hint _ hH, inter_self, add_eq_left] at hadd
    exact (measureReal_eq_zero_iff (ne_top_of_le_ne_top hμH (measure_mono sdiff_subset))).1 hadd
  exact hsplit H hH (ae_eq_set.2 ⟨hHG, hGH⟩)

/-- A set of positive measure on which `0 < h < 1` contains a subset of positive measure on
which `h ∈ (r ^ n, r ^ (n + 1)]` and `1 - h ∈ (r ^ l, r ^ (l + 1)]` for some integers `n, l`. -/
private lemma exists_measure_band_ne_zero {U : Set Ω} {h : Ω → ℝ} (hU : μ U ≠ 0)
    (hUh : ∀ x ∈ U, h x ∈ Ioo 0 1) {r : ℝ} (hr : 1 < r) :
    ∃ n l : ℤ, μ (U ∩ h ⁻¹' Ioc (r ^ n) (r ^ (n + 1)) ∩
      (fun x ↦ 1 - h x) ⁻¹' Ioc (r ^ l) (r ^ (l + 1))) ≠ 0 := by
  by_contra! hB
  refine hU (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun k : ℤ × ℤ ↦ hB k.1 k.2))
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (hUh x hx).1 hr
  obtain ⟨l, hl⟩ := exists_mem_Ioc_zpow (sub_pos.2 (hUh x hx).2) hr
  exact mem_iUnion.2 ⟨(n, l), ⟨hx, hn⟩, hl⟩

/-- **The two-band reverse weak-type inequality.** If `d` vanishes off `A`, and `|d|` lies in
`(r ^ l, r ^ (l + 1)]` on `A ∩ G` and in `(r ^ n, r ^ (n + 1)]` on `A \ G`, then
`‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}`. -/
private lemma eLpNorm_le_of_abs_mem_Ioc {d : Ω → ℝ} {A G : Set Ω} (hA : MeasurableSet A)
    (hG : MeasurableSet G) (hd : AEStronglyMeasurable d μ) {r : ℝ} (hr : 1 < r) {n l : ℤ}
    (hdG : ∀ x ∈ A ∩ G, |d x| ∈ Ioc (r ^ l) (r ^ (l + 1)))
    (hdGc : ∀ x ∈ A \ G, |d x| ∈ Ioc (r ^ n) (r ^ (n + 1))) (hzero : ∀ x ∉ A, d x = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm d p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ := by
  have hrpow (k : ℤ) : r ^ (k + 1) = r * r ^ k := by
    rw [zpow_add_one₀ (zero_lt_one.trans hr).ne', mul_comm]
  have hband : ∀ b : Bool, ∀ x ∈ cond b (A ∩ G) (A \ G),
      |d x| ∈ Ioc (cond b (r ^ l) (r ^ n)) (r * cond b (r ^ l) (r ^ n)) := by
    rintro (_ | _) x hx
    · simpa [hrpow] using hdGc x hx
    · simpa [hrpow] using hdG x hx
  have hcard : ((Fintype.card Bool : ℕ) : ℝ≥0∞) = 2 := by simp
  rw [← hcard]
  refine eLpNorm_le_card_rpow_mul_eLorentzNorm_top (s := fun b ↦ cond b (A ∩ G) (A \ G))
    (a := fun b ↦ ENNReal.ofReal (cond b (r ^ l) (r ^ n)))
    (fun b ↦ by
      cases b <;> simp [(hA.inter hG).nullMeasurableSet, (hA.diff hG).nullMeasurableSet]) hd
    (fun b x hx ↦ ?_) (fun b x hx ↦ ?_) (fun x hx ↦ ?_) hp0 hptop
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hband b x hx).1.le
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (zero_le_one.trans hr.le)]
    exact ENNReal.ofReal_le_ofReal (hband b x hx).2
  · have hxA : x ∉ A := fun hxA ↦ hx (mem_iUnion.2 (by
      by_cases hxG : x ∈ G
      · exact ⟨true, hxA, hxG⟩
      · exact ⟨false, hxA, hxG⟩))
    simp [hzero x hxA]

/-- On a set `A` where `h ∈ (r ^ n, r ^ (n + 1)]` and `1 - h ∈ (r ^ l, r ^ (l + 1)]`, the function
`d = 𝟙_A (𝟙_G - h)` satisfies `|d| ∈ (r ^ l, r ^ (l + 1)]` on `A ∩ G`,
`|d| ∈ (r ^ n, r ^ (n + 1)]` on `A \ G`, and `|d| ≤ 1` everywhere. -/
private lemma abs_indicator_sub_mem_Ioc {A G : Set Ω} {h : Ω → ℝ} {r : ℝ} (hr : 1 < r)
    {n l : ℤ}
    (hA : ∀ x ∈ A, h x ∈ Ioc (r ^ n) (r ^ (n + 1)) ∧ 1 - h x ∈ Ioc (r ^ l) (r ^ (l + 1))) :
    (∀ x ∈ A ∩ G, |A.indicator (G.indicator 1 - h) x| ∈ Ioc (r ^ l) (r ^ (l + 1))) ∧
      (∀ x ∈ A \ G, |A.indicator (G.indicator 1 - h) x| ∈ Ioc (r ^ n) (r ^ (n + 1))) ∧
      ∀ x, |A.indicator (G.indicator 1 - h) x| ≤ 1 := by
  have hpos (k : ℤ) : 0 < r ^ k := zpow_pos (zero_lt_one.trans hr) k
  refine ⟨fun x ⟨hxA, hxG⟩ ↦ ?_, fun x ⟨hxA, hxG⟩ ↦ ?_, fun x ↦ ?_⟩
  · have h1 := (hA x hxA).2
    rwa [indicator_of_mem hxA, Pi.sub_apply, indicator_of_mem hxG, Pi.one_apply,
      abs_of_pos ((hpos l).trans h1.1)]
  · have h0 := (hA x hxA).1
    rwa [indicator_of_mem hxA, Pi.sub_apply, indicator_of_notMem hxG, zero_sub, abs_neg,
      abs_of_pos ((hpos n).trans h0.1)]
  · by_cases hxA : x ∈ A
    · have h0 := (hpos n).trans (hA x hxA).1.1
      have h1 := (hpos l).trans (hA x hxA).2.1
      rw [indicator_of_mem hxA, Pi.sub_apply, abs_le]
      by_cases hxG : x ∈ G <;> simp only [hxG, indicator_of_mem, indicator_of_notMem,
        not_false_eq_true, Pi.one_apply] <;> constructor <;> linarith
    · simp [indicator_of_notMem hxA]

/-- The construction of `exists_difference_on_split` when `F` has finite measure. -/
private lemma exists_difference_on_split_of_measure_ne_top (hmm' : m ≤ m') (hm' : m' ≤ m₀)
    [SigmaFinite (μ.trim (hmm'.trans hm'))] {F G : Set Ω} (hF : MeasurableSet[m] F)
    (hμF : μ F ≠ ∞) (hG : MeasurableSet[m'] G) (hGF : G ⊆ F)
    (hsplit : ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G) {r : ℝ} (hr : 1 < r) :
    ∃ A ⊆ F, MeasurableSet[m] A ∧ μ A ≠ ∞ ∧ ∃ d : Ω → ℝ, StronglyMeasurable[m'] d ∧
      (∀ x, |d x| ≤ 1) ∧ Integrable d μ ∧ (∀ x ∉ A, d x = 0) ∧ ¬ d =ᵐ[μ] 0 ∧
      μ[d | m] =ᵐ[μ] 0 ∧ ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
        eLpNorm d p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ := by
  have hm := hmm'.trans hm'
  set h := μ[G.indicator (1 : Ω → ℝ) | m]
  have hhm : StronglyMeasurable[m] h := stronglyMeasurable_condExp
  obtain ⟨n, l, hk⟩ := exists_measure_band_ne_zero
    (measure_inter_condExp_indicator_mem_Ioo_ne_zero hm hF hμF (hm' G hG) hGF hsplit)
    (fun x hx ↦ hx.2) hr
  set A := F ∩ h ⁻¹' Ioo 0 1 ∩ h ⁻¹' Ioc (r ^ n) (r ^ (n + 1)) ∩
    (fun x ↦ 1 - h x) ⁻¹' Ioc (r ^ l) (r ^ (l + 1))
  have hA : MeasurableSet[m] A :=
    ((hF.inter (hhm.measurable measurableSet_Ioo)).inter (hhm.measurable measurableSet_Ioc)).inter
      ((measurable_const.sub hhm.measurable) measurableSet_Ioc)
  have hAF : A ⊆ F := fun x hx ↦ hx.1.1.1
  have hμA : μ A ≠ ∞ := ne_top_of_le_ne_top hμF (measure_mono hAF)
  set d := A.indicator (G.indicator 1 - h)
  obtain ⟨hdG, hdGc, hd_le⟩ :=
    abs_indicator_sub_mem_Ioc (A := A) (G := G) hr fun x hx ↦ ⟨hx.1.2, hx.2⟩
  have hd_meas : StronglyMeasurable[m'] d :=
    ((stronglyMeasurable_const.indicator hG).sub (hhm.mono hmm')).indicator (hmm' A hA)
  refine ⟨A, hAF, hA, hμA, d, hd_meas, hd_le, ?_, fun x hx ↦ indicator_of_notMem hx _, ?_, ?_,
    fun p hp0 hptop ↦ eLpNorm_le_of_abs_mem_Ioc (hm A hA) (hm' G hG)
      (hd_meas.mono hm').aestronglyMeasurable hr hdG hdGc (fun x hx ↦ indicator_of_notMem hx _)
      hp0 hptop⟩
  · refine Integrable.mono'
      ((integrable_indicator_iff (hm A hA)).2 (integrableOn_const (C := (1 : ℝ)) hμA))
      (hd_meas.mono hm').aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, Real.norm_eq_abs]
      exact hd_le x
    · simp [d, indicator_of_notMem hxA]
  · -- `d` does not vanish on `A`, which has positive measure.
    refine fun hd ↦ hk (measure_mono_null (fun x hxA ↦ ?_) (ae_iff.1 hd))
    by_cases hxG : x ∈ G
    · exact abs_pos.1 ((zpow_pos (zero_lt_one.trans hr) l).trans (hdG x ⟨hxA, hxG⟩).1)
    · exact abs_pos.1 ((zpow_pos (zero_lt_one.trans hr) n).trans (hdGc x ⟨hxA, hxG⟩).1)
  · -- `E[𝟙_A (𝟙_G - h) | m] = 𝟙_A (E[𝟙_G | m] - h) = 0`.
    have hGi : Integrable (G.indicator (1 : Ω → ℝ)) μ :=
      (integrable_indicator_iff (hm' G hG)).2
        (integrableOn_const (C := (1 : ℝ)) (ne_top_of_le_ne_top hμF (measure_mono hGF)))
    have hhi : Integrable h μ := integrable_condExp
    have hsub := condExp_sub hGi hhi m
    rw [condExp_of_stronglyMeasurable hm hhm hhi] at hsub
    filter_upwards [condExp_indicator (hGi.sub hhi) hA, hsub] with x hx hx'
    rw [hx]
    by_cases hxA : x ∈ A
    · simp [indicator_of_mem hxA, hx', h]
    · simp [indicator_of_notMem hxA]

/-- **Mean-zero functions on a splitting set.** Let `m ≤ m' ≤ m₀` with `μ.trim m` σ-finite, let
`F` be measurable for `m`, and let `G ⊆ F` be measurable for `m'` but agree almost everywhere
with no `m`-measurable set. Then for every `r > 1` there are an `m`-measurable set `A ⊆ F` of
finite measure and a function `d : Ω → ℝ` that is strongly measurable for `m'`, bounded by `1`,
integrable, zero outside `A`, not almost everywhere zero, and has `E[d | m] = 0` almost
everywhere, such that `‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}` for every `0 < p < ∞`. -/
theorem exists_difference_on_split (hmm' : m ≤ m') (hm' : m' ≤ m₀)
    [SigmaFinite (μ.trim (hmm'.trans hm'))] {F G : Set Ω} (hF : MeasurableSet[m] F)
    (hG : MeasurableSet[m'] G) (hGF : G ⊆ F) (hsplit : ∀ A, MeasurableSet[m] A → ¬ A =ᵐ[μ] G)
    {r : ℝ} (hr : 1 < r) :
    ∃ A ⊆ F, MeasurableSet[m] A ∧ μ A ≠ ∞ ∧ ∃ d : Ω → ℝ, StronglyMeasurable[m'] d ∧
      (∀ x, |d x| ≤ 1) ∧ Integrable d μ ∧ (∀ x ∉ A, d x = 0) ∧ ¬ d =ᵐ[μ] 0 ∧
      μ[d | m] =ᵐ[μ] 0 ∧ ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
        eLpNorm d p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ := by
  obtain ⟨S, hSF, hS, hμS, hsplitS⟩ :=
    exists_measure_ne_top_inter_split (hmm'.trans hm') hF hGF hsplit
  obtain ⟨A, hAS, hrest⟩ := exists_difference_on_split_of_measure_ne_top hmm' hm' hS hμS
    (hG.inter (hmm' S hS)) inter_subset_right hsplitS hr
  exact ⟨A, hAS.trans hSF, hrest⟩

end MeasureTheory

end TauCeti
