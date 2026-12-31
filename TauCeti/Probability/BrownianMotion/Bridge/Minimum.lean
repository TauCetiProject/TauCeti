/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.Probability.BrownianMotion.Bridge.Stopped
import TauCeti.Probability.BrownianMotion.SeparatedMinima
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Topology.Semicontinuity.CompactInfimum
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The minimum of the Brownian bridge

Almost surely, a Brownian bridge on `[0, 1]` attains its minimum at a single time
(`TauCeti.IsBrownianBridge.ae_existsUnique_argmin`). Hence the Vervaat transform is almost surely
continuous at the path of the bridge (`TauCeti.IsBrownianBridge.ae_continuousAt_vervaat`), as the
continuous mapping theorem requires when a sequence of processes converges in law to the bridge.
And the transformed path is almost surely positive on `(0, 1)`
(`TauCeti.IsBrownianBridge.ae_pos_vervaat`).

The time reversal `t ↦ b (1 - t)` of a Brownian bridge `b` is a Brownian bridge, and the Vervaat
transform almost surely commutes with time reversal, again because the minimum time is unique
(`TauCeti.IsBrownianBridge.ae_vervaat_comp_symm`). So the law of the Vervaat transform of the bridge
is invariant under time reversal (`TauCeti.IsBrownianBridge.identDistrib_vervaat_comp_symm`).

The minima of the bridge over two intervals `[p, q]` and `[r, s]` with `q ≤ r < s` are almost
surely different (`TauCeti.IsBrownianBridge.ae_iInf_Icc_ne`). For `s < 1` this holds because before
time `s` the law of the bridge is absolutely continuous with respect to that of Brownian motion.
With `q = r = 0` it shows that the bridge takes negative values just after time `0`, hence, by time
reversal, just before time `1` (`TauCeti.IsBrownianBridge.ae_exists_neg`). So its minimum over
`[r, 1]` is attained before time `1`, which gives the case `s = 1`. Two different minimum times
would be separated by a time `q < 1` in a countable dense set, and the minima over `[0, q]` and
`[q, 1]` would agree.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149, Lemma 0.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval ContinuousMap
open scoped NNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}

/-- `IsBrownianBridge.ae_iInf_Icc_ne` for intervals which end before time `1`. -/
private theorem IsBrownianBridge.ae_iInf_Icc_ne_of_lt_one (hb : IsBrownianBridge b P) {p q r s : I}
    (hqr : q ≤ r) (hrs : r < s) (hs : s < 1) :
    ∀ᵐ ω ∂P, ⨅ u : Icc p q, b ω u ≠ ⨅ u : Icc r s, b ω u := by
  -- Brownian motion on `[0, 1]`, as the restriction of the paths of Wiener measure.
  let B (ω : C(ℝ≥0, ℝ)) : C(I, ℝ) := ω.comp ⟨toNNReal, toNNReal_continuous⟩
  have hB : IsBrownianOnUnit B wienerMeasure := isBrownianOnUnit_comp_toNNReal_wienerMeasure
  have hBinf (ω : C(ℝ≥0, ℝ)) (a c : I) :
      ⨅ u : Icc a c, B ω u = ⨅ u : Icc (toNNReal a) (toNNReal c), ω u := by
    rw [← sInf_image', ← sInf_image', ← image_toNNReal_Icc, ← image_comp]
    simp [B]
  -- The two minima only depend on the path stopped at `s`.
  have hstop (f : C(I, ℝ)) {a c : I} (hc : c ≤ s) :
      ⨅ u : Icc a c, stopAt s f u = ⨅ u : Icc a c, f u :=
    iInf_congr fun u ↦ by rw [stopAt_apply, min_eq_left (u.property.2.trans hc)]
  have hcont (a c : I) : Continuous fun f : C(I, ℝ) ↦ ⨅ u : Icc a c, f u :=
    Continuous.iInf_apply_of_compactSpace (f := fun (f : C(I, ℝ)) (u : Icc a c) ↦ f u) (by fun_prop)
  have hB' : ∀ᵐ f ∂wienerMeasure.map fun ω ↦ stopAt s (B ω),
      ⨅ u : Icc p q, f u ≠ ⨅ u : Icc r s, f u := by
    refine (ae_map_iff ((continuous_stopAt s).measurable.comp_aemeasurable hB.aemeasurable)
      (measurableSet_eq_fun (hcont p q).measurable (hcont r s).measurable).compl).2 ?_
    filter_upwards [isBrownianReal_eval_wienerMeasure.ae_iInf_Icc_ne (p := toNNReal p)
      (toNNReal_le_toNNReal.2 hqr) (toNNReal_lt_toNNReal.2 hrs)] with ω hω
    rwa [Function.comp_apply, hstop _ (hqr.trans hrs.le), hstop _ le_rfl, hBinf, hBinf]
  filter_upwards [ae_of_ae_map ((continuous_stopAt s).measurable.comp_aemeasurable hb.aemeasurable)
    ((hb.absolutelyContinuous_map_stopAt hB (coe_lt_one.2 hs)).ae_le hB')] with ω hω
  rwa [Function.comp_apply, hstop _ (hqr.trans hrs.le), hstop _ le_rfl] at hω

/-- Almost surely, a Brownian bridge takes negative values on `[r, 1]`, for `r < 1`. -/
theorem IsBrownianBridge.ae_exists_neg (hb : IsBrownianBridge b P) {r : I} (hr : r < 1) :
    ∀ᵐ ω ∂P, ∃ u ∈ Icc r 1, b ω u < 0 := by
  obtain ⟨c, hrc, hc1⟩ := exists_between hr
  filter_upwards [hb.comp_symm.ae_iInf_Icc_ne_of_lt_one (p := 0) le_rfl
    (symm_one ▸ symm_lt_symm.2 hc1) (symm_zero ▸ symm_lt_symm.2 (nonneg'.trans_lt hrc)),
    hb.ae_eval_one] with ω hω h1
  by_contra! h
  have hmin (u : I) (hu : u ≤ σ c) : (b ω).comp ⟨σ, continuous_symm⟩ 0 ≤
      (b ω).comp ⟨σ, continuous_symm⟩ u := by
    simpa [h1] using h (σ u) ⟨hrc.le.trans (le_symm_comm.1 hu), le_one'⟩
  refine hω ?_
  rw [IsMinOn.iInf_eq (s := Icc 0 0) ⟨le_rfl, le_rfl⟩ fun u hu ↦ hmin u (hu.2.trans nonneg'),
    IsMinOn.iInf_eq (s := Icc 0 (σ c)) ⟨le_rfl, nonneg'⟩ fun u hu ↦ hmin u hu.2]

/-- For `q ≤ r < s`, the minima of a Brownian bridge over `[p, q]` and `[r, s]` are almost surely
different. For `q < p` the first interval is empty and its infimum is `0` by convention; the
statement still holds. -/
theorem IsBrownianBridge.ae_iInf_Icc_ne (hb : IsBrownianBridge b P) {p q r s : I} (hqr : q ≤ r)
    (hrs : r < s) : ∀ᵐ ω ∂P, ⨅ u : Icc p q, b ω u ≠ ⨅ u : Icc r s, b ω u := by
  rcases (le_one' : s ≤ 1).lt_or_eq with hs | rfl
  · exact hb.ae_iInf_Icc_ne_of_lt_one hqr hrs hs
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  have hsep : ∀ᵐ ω ∂P, ∀ s ∈ D, r < s → s < 1 →
      ⨅ u : Icc p q, b ω u ≠ ⨅ u : Icc r s, b ω u := by
    simp only [ae_ball_iff hDc, Filter.eventually_imp_distrib_left]
    exact fun s _ hrs hs ↦ hb.ae_iInf_Icc_ne_of_lt_one hqr hrs hs
  filter_upwards [hsep, hb.ae_exists_neg hrs, hb.ae_eval_one] with ω hω ⟨u, hu, hneg⟩ h1
  -- The minimum over `[r, 1]` is attained at a time `v < 1`, so it is also the minimum over
  -- `[r, s]` for some `s < 1`.
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, hu⟩ (b ω).continuous.continuousOn
  have hv1 : v < 1 := lt_of_le_of_ne le_one' fun h ↦ ((hmin hu).trans_lt hneg).ne (h ▸ h1)
  obtain ⟨s, hsD, hvs, hs1⟩ := hD.exists_between hv1
  rw [hmin.iInf_eq hv, ← IsMinOn.iInf_eq (s := Icc r s) ⟨hv.1, hvs.le⟩
    (hmin.of_subset (Icc_subset_Icc_right le_one'))]
  exact hω s hsD (hv.1.trans_lt hvs) hs1

/-- **The Brownian bridge attains its minimum at a unique time**, almost surely. -/
theorem IsBrownianBridge.ae_existsUnique_argmin (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, ∃! s : I, ∀ t : I, b ω s ≤ b ω t := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  have hsep : ∀ᵐ ω ∂P, ∀ q ∈ D, q < 1 → ⨅ u : Icc 0 q, b ω u ≠ ⨅ u : Icc q 1, b ω u := by
    simp only [ae_ball_iff hDc, Filter.eventually_imp_distrib_left]
    exact fun q _ hq ↦ hb.ae_iInf_Icc_ne le_rfl hq
  filter_upwards [hsep] with ω hω
  have huniq (u v : I) (hu : ∀ t, b ω u ≤ b ω t) (hv : ∀ t, b ω v ≤ b ω t) : ¬ u < v := fun huv ↦ by
    obtain ⟨q, hq, huq, hqv⟩ := hD.exists_between huv
    refine hω q hq (hqv.trans_le le_one') ?_
    rw [IsMinOn.iInf_eq (s := Icc 0 q) ⟨nonneg', huq.le⟩ fun t _ ↦ hu t,
      IsMinOn.iInf_eq (s := Icc q 1) ⟨hqv.le, le_one'⟩ fun t _ ↦ hv t]
    exact (hu v).antisymm (hv u)
  exact ⟨firstArgmin (b ω), apply_firstArgmin_le (b ω), fun u hu ↦
    (firstArgmin_le hu).antisymm' (not_lt.1 (huniq _ u (apply_firstArgmin_le (b ω)) hu))⟩

/-- Almost surely, a Brownian bridge attains its minimum over `[0, 1]` at no more than one time of
`[0, 1)`. -/
theorem IsBrownianBridge.ae_subsingleton_argmin (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, {s : I | (s : ℝ) < 1 ∧ ∀ t : I, b ω s ≤ b ω t}.Subsingleton := by
  filter_upwards [hb.ae_existsUnique_argmin] with ω hω
  exact fun _ hs _ ht ↦ hω.unique hs.2 ht.2

/-- Almost every path of a Brownian bridge is a loop, hence its own drift-corrected path. -/
theorem IsBrownianBridge.ae_driftCorrected_eq_self (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, driftCorrected (b ω) = b ω := by
  filter_upwards [hb.ae_eval_zero, hb.ae_eval_one] with ω h0 h1
  exact driftCorrected_eq_self_of_apply_zero_eq_apply_one (h0.trans h1.symm)

/-- The Vervaat transform is continuous at almost every path of a Brownian bridge. -/
theorem IsBrownianBridge.ae_continuousAt_vervaat (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, ContinuousAt vervaat (b ω) := by
  filter_upwards [hb.ae_subsingleton_argmin, hb.ae_eval_zero, hb.ae_eval_one] with ω hω h0 h1
  exact continuousAt_vervaat (h0.trans h1.symm) hω

/-- The Vervaat transform of a Brownian bridge is almost surely positive on `(0, 1)`. -/
theorem IsBrownianBridge.ae_pos_vervaat (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < vervaat (b ω) t := by
  filter_upwards [hb.ae_subsingleton_argmin, hb.ae_driftCorrected_eq_self] with ω hω h t h0 h1
  exact vervaat_pos_of_unique_min (by rwa [h]) (coe_pos.1 h0) (coe_lt_one.1 h1)

/-- Almost surely, the Vervaat transform of the time reversal `t ↦ b (1 - t)` of a Brownian bridge
`b` is the time reversal of the Vervaat transform of `b`. -/
theorem IsBrownianBridge.ae_vervaat_comp_symm (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, vervaat ((b ω).comp ⟨σ, continuous_symm⟩) =
      (vervaat (b ω)).comp ⟨σ, continuous_symm⟩ := by
  filter_upwards [hb.ae_subsingleton_argmin, hb.ae_driftCorrected_eq_self] with ω hω h
  exact vervaat_comp_symm_of_unique_min (by rwa [h])

/-- **The law of the Vervaat transform of a Brownian bridge is invariant under time reversal**: for
a Brownian bridge `b`, the random paths `t ↦ vervaat b (1 - t)` and `vervaat b` have the same law
on `C([0, 1])`. -/
theorem IsBrownianBridge.identDistrib_vervaat_comp_symm (hb : IsBrownianBridge b P) :
    IdentDistrib (fun ω ↦ (vervaat (b ω)).comp ⟨σ, continuous_symm⟩) (fun ω ↦ vervaat (b ω))
      P P := by
  have h := (hb.comp_symm.hasLaw.identDistrib hb.hasLaw).comp measurable_vervaat
  exact h.congr hb.ae_vervaat_comp_symm .rfl

end TauCeti
