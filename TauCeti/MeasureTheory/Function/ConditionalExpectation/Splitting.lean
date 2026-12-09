/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Measure.Restrict.Exhaustion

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
In the application to predictable martingale transforms, the coefficient of the transform is first
set to zero on the part of `F` where `m'` does not split; testing a weak-type estimate for the
transform against these functions then bounds this effective coefficient on `F` by `2 ^ (1 / p)`
times the weak-type constant.

The construction first replaces `G` by `G ∩ S` for an `m`-measurable `S ⊆ F` of finite measure on
which `G` still agrees almost everywhere with no `m`-measurable set
(`TauCeti.exists_subset_measure_ne_top_not_eventuallyMeasurableSet_inter`). It then takes
`h = E[𝟙_G | m]`, which satisfies `0 ≤ h ≤ 1`. The set of `x ∈ S` where `0 < h x < 1` has positive
measure, since otherwise `G` would agree almost everywhere with `S ∩ {h > 0}`
(`TauCeti.MeasureTheory.measure_inter_condExp_indicator_mem_Ioo_ne_zero`). It contains an
`m`-measurable band `A` of positive measure in which both `h` and `1 - h` vary by at most the
factor `r` (`TauCeti.MeasureTheory.exists_measure_inter_preimage_Ioc_zpow_ne_zero`). The function
`d = 𝟙_A (𝟙_G - h)` takes two nearly constant absolute values, and
`TauCeti.eLpNorm_le_mul_eLorentzNorm_top_of_bands` gives the norm comparison.

## Main results

* `TauCeti.MeasureTheory.exists_difference_on_split`: the mean-zero function on a splitting set.
* `TauCeti.MeasureTheory.measure_inter_condExp_indicator_mem_Ioo_ne_zero`: a set that is not
  measurable modulo null sets has conditional probability strictly between `0` and `1` on a set
  of positive measure.
* `TauCeti.MeasureTheory.exists_measure_inter_preimage_Ioc_zpow_ne_zero`: two positive functions lie
  simultaneously in geometric bands on a set of positive measure.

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

/-- **Conditional probabilities of a set that is not measurable modulo null sets.** Let `G ⊆ S`
with `S` measurable for `m` of finite measure. If `G` agrees almost everywhere with no
`m`-measurable set, then `0 < E[𝟙_G | m] < 1` on a subset of `S` of positive measure. -/
theorem measure_inter_condExp_indicator_mem_Ioo_ne_zero (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {S G : Set Ω} (hS : MeasurableSet[m] S) (hμS : μ S ≠ ∞)
    (hG : MeasurableSet G) (hGS : G ⊆ S) (hsplit : ¬ EventuallyMeasurableSet m (ae μ) G) :
    μ (S ∩ μ[G.indicator (1 : Ω → ℝ) | m] ⁻¹' Ioo 0 1) ≠ 0 := by
  set h := μ[G.indicator (1 : Ω → ℝ) | m]
  have hGi : Integrable (G.indicator (1 : Ω → ℝ)) μ := (integrable_indicator_iff hG).2
    (integrableOn_const (C := (1 : ℝ)) (measure_ne_top_of_subset hGS hμS))
  have hSi : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_indicator_iff (hm S hS)).2 (integrableOn_const (C := (1 : ℝ)) hμS)
  -- `h > 0` almost everywhere on `G`, and `1 - h = E[𝟙_S - 𝟙_G | m] > 0` almost everywhere on
  -- `S \ G`.
  have hpos := hGi.ae_pos_imp_condExp_pos hm
    (.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one))
  have hlt := (hSi.sub hGi).ae_pos_imp_condExp_pos hm (.of_forall fun x ↦
    sub_nonneg.2 (indicator_le_indicator_of_subset hGS (fun _ ↦ zero_le_one) x))
  have hsub := condExp_sub hSi hGi m
  rw [condExp_of_stronglyMeasurable hm (stronglyMeasurable_one.indicator hS) hSi] at hsub
  -- Otherwise `G` agrees almost everywhere with the `m`-measurable set `S ∩ {h > 0}`.
  refine fun hU ↦ hsplit ⟨S ∩ h ⁻¹' Ioi 0,
    hS.inter (stronglyMeasurable_condExp.measurable measurableSet_Ioi), eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hpos, hlt, hsub, measure_eq_zero_iff_ae_notMem.1 hU] with x hxpos hxlt hxsub hxU
  refine ⟨fun hxG ↦ ⟨hGS hxG, hxpos (by simp [hxG])⟩, fun ⟨hxS, hxh⟩ ↦ ?_⟩
  by_contra hxG
  have h1 := hxlt (by simp [hxS, hxG])
  rw [hxsub] at h1
  simp only [Pi.sub_apply, indicator_of_mem hxS, Pi.one_apply, sub_pos] at h1
  exact hxU ⟨hxS, hxh, h1⟩

/-- **Simultaneous geometric bands.** If `f` and `g` are positive on a set `U` of positive measure
and `r > 1`, then for some integers `n` and `l` the points `x ∈ U` with
`f x ∈ (r ^ n, r ^ (n + 1)]` and `g x ∈ (r ^ l, r ^ (l + 1)]` form a set of positive measure. -/
theorem exists_measure_inter_preimage_Ioc_zpow_ne_zero {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] [ExistsAddOfLE K] {U : Set Ω} {f g : Ω → K}
    (hU : μ U ≠ 0) (hf : ∀ x ∈ U, 0 < f x) (hg : ∀ x ∈ U, 0 < g x) {r : K} (hr : 1 < r) :
    ∃ n l : ℤ, μ (U ∩ f ⁻¹' Ioc (r ^ n) (r ^ (n + 1)) ∩ g ⁻¹' Ioc (r ^ l) (r ^ (l + 1))) ≠ 0 := by
  by_contra! hB
  refine hU (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun k : ℤ × ℤ ↦ hB k.1 k.2))
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (hf x hx) hr
  obtain ⟨l, hl⟩ := exists_mem_Ioc_zpow (hg x hx) hr
  exact mem_iUnion.2 ⟨(n, l), ⟨hx, hn⟩, hl⟩

/-- On a set `A` where `h ∈ (r ^ n, r ^ (n + 1)]` and `1 - h ∈ (r ^ l, r ^ (l + 1)]`, the function
`d = 𝟙_A (𝟙_G - h)` satisfies `‖d‖_p ≤ 2 ^ (1 / p) r ‖d‖_{p, ∞}`, since `|d| = 1 - h` on `A ∩ G`
and `|d| = h` on `A \ G`. -/
private lemma eLpNorm_indicator_indicator_sub_le {A G : Set Ω} {h : Ω → ℝ}
    (hd : AEStronglyMeasurable (A.indicator (G.indicator 1 - h)) μ) {r : ℝ} (hr : 1 < r)
    {n l : ℤ}
    (hA : ∀ x ∈ A, h x ∈ Ioc (r ^ n) (r ^ (n + 1)) ∧ 1 - h x ∈ Ioc (r ^ l) (r ^ (l + 1)))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm (A.indicator (G.indicator 1 - h)) p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r *
      eLorentzNorm (A.indicator (G.indicator 1 - h)) p ∞ μ := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrpow (k : ℤ) : r ^ (k + 1) = r * r ^ k := by rw [zpow_add_one₀ hr0.ne', mul_comm]
  have hband (b : Bool) (x : Ω) (hx : x ∈ cond b (A ∩ G) (A \ G)) :
      |A.indicator (G.indicator 1 - h) x| ∈
        Ioc (cond b (r ^ l) (r ^ n)) (r * cond b (r ^ l) (r ^ n)) := by
    have hxA : x ∈ A := by cases b <;> exact hx.1
    have hh := hA x hxA
    have hIcc : h x ∈ Icc 0 1 := ⟨((zpow_pos hr0 n).trans hh.1.1).le,
      (sub_pos.1 ((zpow_pos hr0 l).trans hh.2.1)).le⟩
    rw [indicator_of_mem hxA, Pi.sub_apply, abs_indicator_one_sub_of_mem_Icc G x hIcc]
    cases b
    · simpa [hx.2, hrpow] using hh.1
    · simpa [hx.2, hrpow] using hh.2
  have hcard : ((Fintype.card Bool : ℕ) : ℝ≥0∞) = 2 := by simp
  rw [← hcard]
  refine eLpNorm_le_mul_eLorentzNorm_top_of_bands (s := fun b ↦ cond b (A ∩ G) (A \ G))
    (a := fun b ↦ ENNReal.ofReal (cond b (r ^ l) (r ^ n))) hd
    (fun b ↦ .of_forall fun x hx ↦ ?_) (fun b ↦ .of_forall fun x hx ↦ ?_)
    (.of_forall fun x hx ↦ ?_) hp0 hptop
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hband b x hx).1.le
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hr0.le]
    exact ENNReal.ofReal_le_ofReal (hband b x hx).2
  · have hxA : x ∉ A := fun hxA ↦ by
      by_cases hxG : x ∈ G
      · exact hx (mem_iUnion.2 ⟨true, hxA, hxG⟩)
      · exact hx (mem_iUnion.2 ⟨false, hxA, hxG⟩)
    simp [indicator_of_notMem hxA]

/-- The construction of `exists_difference_on_split` when `F` has finite measure. -/
private lemma exists_difference_on_split_of_measure_ne_top (hmm' : m ≤ m') (hm' : m' ≤ m₀)
    [SigmaFinite (μ.trim (hmm'.trans hm'))] {F G : Set Ω} (hF : MeasurableSet[m] F)
    (hμF : μ F ≠ ∞) (hG : MeasurableSet[m'] G) (hGF : G ⊆ F)
    (hsplit : ¬ EventuallyMeasurableSet m (ae μ) G) {r : ℝ} (hr : 1 < r) :
    ∃ A ⊆ F, MeasurableSet[m] A ∧ μ A ≠ ∞ ∧ ∃ d : Ω → ℝ, StronglyMeasurable[m'] d ∧
      (∀ x, |d x| ≤ 1) ∧ Integrable d μ ∧ (∀ x ∉ A, d x = 0) ∧ ¬ d =ᵐ[μ] 0 ∧
      μ[d | m] =ᵐ[μ] 0 ∧ ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
        eLpNorm d p μ ≤ 2 ^ (p⁻¹).toReal * ENNReal.ofReal r * eLorentzNorm d p ∞ μ := by
  classical
  have hm := hmm'.trans hm'
  set h := μ[G.indicator (1 : Ω → ℝ) | m]
  have hhm : StronglyMeasurable[m] h := stronglyMeasurable_condExp
  obtain ⟨n, l, hk⟩ := exists_measure_inter_preimage_Ioc_zpow_ne_zero
    (measure_inter_condExp_indicator_mem_Ioo_ne_zero hm hF hμF (hm' G hG) hGF hsplit)
    (fun x hx ↦ hx.2.1) (fun x hx ↦ sub_pos.2 hx.2.2) hr
  set A := F ∩ h ⁻¹' Ioo 0 1 ∩ h ⁻¹' Ioc (r ^ n) (r ^ (n + 1)) ∩
    (fun x ↦ 1 - h x) ⁻¹' Ioc (r ^ l) (r ^ (l + 1))
  have hA : MeasurableSet[m] A :=
    ((hF.inter (hhm.measurable measurableSet_Ioo)).inter (hhm.measurable measurableSet_Ioc)).inter
      ((measurable_const.sub hhm.measurable) measurableSet_Ioc)
  have hAF : A ⊆ F := fun x hx ↦ hx.1.1.1
  set d := A.indicator (G.indicator 1 - h)
  -- On `A`, `|d|` is `1 - h` on `G` and `h` off `G`, where `0 < h < 1`.
  have hdA (x : Ω) (hx : x ∈ A) : |d x| = if x ∈ G then 1 - h x else h x := by
    rw [show d x = G.indicator 1 x - h x from indicator_of_mem hx _]
    exact abs_indicator_one_sub_of_mem_Icc G x (Ioo_subset_Icc_self hx.1.1.2)
  have hd_meas : StronglyMeasurable[m'] d :=
    ((stronglyMeasurable_const.indicator hG).sub (hhm.mono hmm')).indicator (hmm' A hA)
  have hGi : Integrable (G.indicator (1 : Ω → ℝ)) μ := (integrable_indicator_iff (hm' G hG)).2
    (integrableOn_const (C := (1 : ℝ)) (measure_ne_top_of_subset hGF hμF))
  refine ⟨A, hAF, hA, measure_ne_top_of_subset hAF hμF, d, hd_meas, fun x ↦ ?_,
    (hGi.sub integrable_condExp).indicator (hm A hA), fun x hx ↦ indicator_of_notMem hx _, ?_,
    ?_, fun p hp0 hptop ↦ eLpNorm_indicator_indicator_sub_le
      (hd_meas.mono hm').aestronglyMeasurable hr (fun x hx ↦ ⟨hx.1.2, hx.2⟩) hp0 hptop⟩
  · by_cases hxA : x ∈ A
    · have hx := hxA.1.1.2
      rw [hdA x hxA]
      split_ifs <;> linarith [hx.1, hx.2]
    · simp [d, indicator_of_notMem hxA]
  · -- `d` does not vanish on `A`, which has positive measure.
    refine fun hd ↦ hk (measure_mono_null (fun x hxA ↦ abs_pos.1 ?_) (ae_iff.1 hd))
    rw [hdA x hxA]
    split_ifs
    exacts [sub_pos.2 hxA.1.1.2.2, hxA.1.1.2.1]
  · -- `E[𝟙_A (𝟙_G - h) | m] = 𝟙_A E[𝟙_G - E[𝟙_G | m] | m] = 0`.
    filter_upwards [condExp_indicator (hGi.sub integrable_condExp) hA,
      condExp_sub_condExp (μ := μ) m (G.indicator (1 : Ω → ℝ))] with x hx hx'
    rw [hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      exact hx'
    · exact indicator_of_notMem hxA _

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
    exists_subset_measure_ne_top_not_eventuallyMeasurableSet_inter (hmm'.trans hm') hF hGF
      fun ⟨A, hA, hGA⟩ ↦ hsplit A hA hGA.symm
  obtain ⟨A, hAS, hrest⟩ := exists_difference_on_split_of_measure_ne_top hmm' hm' hS hμS
    (hG.inter (hmm' S hS)) inter_subset_right hsplitS hr
  exact ⟨A, hAS.trans hSF, hrest⟩

end MeasureTheory

end TauCeti
