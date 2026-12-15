/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Almost everywhere eventually constant sequences of maps

Let `F n : α → β` be almost everywhere measurable maps, and let `g : α → β` be a map such that,
for almost every `a`, the sequence `F n a` is eventually equal to `g a`. No topology on `β` is
necessary. On a measurable conull set, the preimage of a measurable set `A` under `g` is the set
of points `a` with `F n a ∈ A` for all large `n`, so `g` is almost everywhere measurable. For a
finite measure, the measures of the preimages of `A` under `F n` tend to the measure of the
preimage under `g`.

## Main results

* `AEMeasurable.of_ae_eventually_eq`: an almost everywhere eventual value of a sequence of almost
  everywhere measurable maps is almost everywhere measurable.
* `MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq`: the measures of the preimages of
  a measurable set converge.
-/

public section

open MeasureTheory Filter Topology

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {F : ℕ → α → β} {g : α → β}

/-- **An almost everywhere eventual value is almost everywhere measurable.** If each `F n` is
almost everywhere measurable and for almost every `a` the sequence `F n a` is eventually equal to
`g a`, then `g` is almost everywhere measurable. -/
theorem AEMeasurable.of_ae_eventually_eq (hF : ∀ n, AEMeasurable (F n) μ)
    (h : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, F n a = g a) : AEMeasurable g μ := by
  classical
  have hgood : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, (hF n).mk (F n) a = g a := by
    filter_upwards [h, ae_all_iff.2 fun n => (hF n).ae_eq_mk] with a ha hmk
    exact ha.mono fun n hn => (hmk n).symm.trans hn
  obtain ⟨s, hs, hsm, hsμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨s.piecewise ((hF 0).mk (F 0)) g, ?_, ?_⟩
  · intro A hA
    -- Off `s`, the preimage of `A` is the set of points that eventually map into `A`.
    have hL : MeasurableSet (⋃ n, ⋂ m, ⋂ (_ : n ≤ m), (hF m).mk (F m) ⁻¹' A) :=
      .iUnion fun n => .iInter fun m => .iInter fun _ => (hF m).measurable_mk hA
    have hpre : s.piecewise ((hF 0).mk (F 0)) g ⁻¹' A =
        (s ∩ (hF 0).mk (F 0) ⁻¹' A) ∪ (sᶜ ∩ ⋃ n, ⋂ m, ⋂ (_ : n ≤ m), (hF m).mk (F m) ⁻¹' A) := by
      ext a
      by_cases has : a ∈ s
      · simp [has]
      · have hev : ∀ᶠ n in atTop, (hF n).mk (F n) a = g a := by
          by_contra hn
          exact has (hs (a := a) hn)
        obtain ⟨k, hk⟩ := eventually_atTop.1 hev
        simp only [Set.mem_preimage, Set.piecewise_eq_of_notMem s _ _ has, Set.mem_union,
          Set.mem_inter_iff, has, false_and, false_or, Set.mem_compl_iff, not_false_eq_true,
          true_and, Set.mem_iUnion, Set.mem_iInter]
        refine ⟨fun hgA => ⟨k, fun m hm => by rw [hk m hm]; exact hgA⟩, fun ⟨n, hn⟩ => ?_⟩
        rw [← hk (Max.max n k) (le_max_right _ _)]
        exact hn _ (le_max_left _ _)
    rw [hpre]
    exact (hsm.inter ((hF 0).measurable_mk hA)).union (hsm.compl.inter hL)
  · filter_upwards [compl_mem_ae_iff.mpr hsμ] with a ha
    rw [Set.piecewise_eq_of_notMem s _ _ ha]

/-- If each `F n` is almost everywhere measurable and for almost every `a` the sequence `F n a`
is eventually equal to `g a`, then for a finite measure and a measurable set `A`, the measure of
`F n ⁻¹' A` tends to the measure of `g ⁻¹' A`. -/
theorem MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq [IsFiniteMeasure μ]
    (hF : ∀ n, AEMeasurable (F n) μ) (h : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, F n a = g a) {A : Set β}
    (hA : MeasurableSet A) : Tendsto (fun n => μ (F n ⁻¹' A)) atTop (𝓝 (μ (g ⁻¹' A))) := by
  have hg := AEMeasurable.of_ae_eventually_eq hF h
  have hind : ∀ G : α → β, AEMeasurable G μ →
      μ (G ⁻¹' A) = ∫⁻ a, A.indicator 1 (G a) ∂μ := fun G hG => by
    rw [← lintegral_map' (measurable_one.indicator hA).aemeasurable hG, lintegral_indicator_one hA,
      Measure.map_apply_of_aemeasurable hG hA]
  rw [hind g hg]
  refine (tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun n => (measurable_one.indicator hA).comp_aemeasurable (hF n))
    (fun n => ae_of_all _ fun a =>
      Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one))
    (by simp) (h.mono fun a ha => tendsto_const_nhds.congr' (ha.mono fun n hn => ?_))).congr
    fun n => (hind (F n) (hF n)).symm
  simp only [Function.comp_apply, hn]
