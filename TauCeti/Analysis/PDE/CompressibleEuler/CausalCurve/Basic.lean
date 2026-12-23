/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence
import TauCeti.Analysis.Convex.Measure
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz.Union
import TauCeti.Topology.Order.Interval.Basic

/-!
# Causal curves of a sound-cone field: restriction, localisation and straight segments

The causal curves of a cone field `κ = (c, v)` on a subset `D` of the spacetime `ℝ × E` are defined
in `TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence`. This file has the elementary
operations on them, and the existence of straight causal curves near a point.

## Main results

* `TauCeti.CompressibleEuler.IsCausalCurve.restrict`: a causal curve restricts to every
  subinterval.
* `TauCeti.CompressibleEuler.IsCausalCurve.union`: concatenation of causal curves.
* `TauCeti.CompressibleEuler.isCausalCurve_of_forall_Icc`: a curve which is causal on every compact
  subinterval is causal.
* `TauCeti.CompressibleEuler.exists_isPastCausalCurve_add_smul` and
  `TauCeti.CompressibleEuler.exists_isCausalCurve_Icc_add_smul`: let the cone field be continuous at
  `p` within `D`. Then a velocity in the open cone at `p` gives a causal segment in `D` which ends
  at `p` if `D` is a neighbourhood of `p` within the times up to that of `p`, and one which starts
  at `p` if `D` is a neighbourhood of `p` within the times from that of `p` on.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019).
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D D' : Set (ℝ × E)} {p : ℝ × E} {J J' J₁ J₂ : Set ℝ} {x y : ℝ → E}

/-! ### Operations on causal curves -/

/-- A causal curve is continuous. -/
theorem IsCausalCurve.continuousOn (hx : IsCausalCurve κ D J x) : ContinuousOn x J :=
  hx.locallyLipschitzOn.continuousOn

/-- A continuous cone field is continuous along a causal curve. -/
theorem IsCausalCurve.continuousOn_comp (hx : IsCausalCurve κ D J x) (hκ : ContinuousOn κ D) :
    ContinuousOn (fun t ↦ κ (t, x t)) J :=
  hκ.comp (continuousOn_id.prodMk hx.continuousOn) hx.mem

/-- A causal curve in `D` whose graph lies in `D'` is a causal curve in `D'`. -/
theorem IsCausalCurve.of_mem (hx : IsCausalCurve κ D J x) (h : ∀ t ∈ J, (t, x t) ∈ D') :
    IsCausalCurve κ D' J x :=
  ⟨hx.ordConnected, h, hx.locallyLipschitzOn, hx.ae_norm_sub_le⟩

/-- A causal curve in `D` is a causal curve in every larger set. -/
theorem IsCausalCurve.mono (hx : IsCausalCurve κ D J x) (h : D ⊆ D') : IsCausalCurve κ D' J x :=
  hx.of_mem fun t ht ↦ h (hx.mem t ht)

/-- Being a causal curve on `J` only depends on the values of the curve on `J`. -/
theorem IsCausalCurve.congr (hx : IsCausalCurve κ D J x) (h : EqOn y x J) :
    IsCausalCurve κ D J y := by
  refine ⟨hx.ordConnected, fun t ht ↦ h ht ▸ hx.mem t ht, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨K, s, hs, hK⟩ := hx.locallyLipschitzOn ht
    exact ⟨K, s ∩ J, inter_mem hs self_mem_nhdsWithin,
      (hK.mono inter_subset_left).congr fun r hr ↦ h hr.2⟩
  · filter_upwards [hx.ae_norm_sub_le] with t ht htJ
    rw [derivWithin_congr h (h htJ), h htJ]
    exact ⟨(ht htJ).1.congr h (h htJ), (ht htJ).2⟩

/-- **Restriction.** A causal curve is causal on every subinterval. -/
theorem IsCausalCurve.restrict (hx : IsCausalCurve κ D J x) (hJ' : J'.OrdConnected)
    (h : J' ⊆ J) : IsCausalCurve κ D J' x := by
  refine ⟨hJ', fun t ht ↦ hx.mem t (h ht), hx.locallyLipschitzOn.mono h, ?_⟩
  filter_upwards [hx.ae_norm_sub_le, hJ'.convex.ae_mem_interior] with t ht hn htJ
  have hset : J =ᶠ[𝓝 t] J' := by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hn htJ)] with r hr using ⟨fun _ ↦ hr, fun _ ↦ h hr⟩
  rw [← derivWithin_congr_set hset]
  exact ⟨(ht (h htJ)).1.mono h, (ht (h htJ)).2⟩

/-- The part of a causal curve in `D` before one of its times `t` is a past causal curve ending at
`(t, x t)`. -/
theorem IsCausalCurve.isPastCausalCurve (hx : IsCausalCurve κ D J x) {t : ℝ} (ht : t ∈ J) :
    IsPastCausalCurve κ D (t, x t) (J ∩ Iic t) x :=
  ⟨hx.restrict (hx.ordConnected.inter ordConnected_Iic) inter_subset_left,
    ⟨⟨ht, le_rfl⟩, fun _ hs ↦ hs.2⟩, rfl⟩

/-- **Localisation.** A curve over an interval `J` is causal if it is causal on every compact
subinterval of `J`. -/
theorem isCausalCurve_of_forall_Icc (hJ : J.OrdConnected)
    (h : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → IsCausalCurve κ D (Icc a b) x) : IsCausalCurve κ D J x := by
  refine ⟨hJ, fun t ht ↦ (h t ht t ht le_rfl).mem t ⟨le_rfl, le_rfl⟩, fun t ht ↦ ?_, ?_⟩
  · -- A compact subinterval which is a neighbourhood of `t` in `J`.
    obtain ⟨a, b, habJ, hat, -, hn⟩ := hJ.exists_Icc_mem_nhdsWithin ht ht
    have hab : a ≤ b := hat.1.trans hat.2
    obtain ⟨K, s, hs, hK⟩ :=
      (h a (habJ ⟨le_rfl, hab⟩) b (habJ ⟨hab, le_rfl⟩) hab).locallyLipschitzOn hat
    exact ⟨K, s, nhdsWithin_le_of_mem hn hs, hK⟩
  · refine ae_of_mem_of_ae_of_mem_inter_Ioo fun a b ha hb hab ↦ ?_
    filter_upwards [(h a ha b hb hab.le).ae_norm_sub_le] with t ht htJ
    have hset : Icc a b =ᶠ[𝓝 t] J := by
      filter_upwards [Icc_mem_nhds htJ.2.1 htJ.2.2] with s hs using
        ⟨fun _ ↦ hJ.out ha hb hs, fun _ ↦ hs⟩
    obtain ⟨hd, hw⟩ := ht (Ioo_subset_Icc_self htJ.2)
    exact ⟨(differentiableWithinAt_congr_set hset).1 hd, by rwa [← derivWithin_congr_set hset]⟩

/-- **Concatenation.** A curve which is causal on an interval with greatest element `b` and on an
interval with least element `b` is causal on their union. -/
theorem IsCausalCurve.union (h₁ : IsCausalCurve κ D J₁ x) (h₂ : IsCausalCurve κ D J₂ x) {b : ℝ}
    (hb₁ : IsGreatest J₁ b) (hb₂ : IsLeast J₂ b) : IsCausalCurve κ D (J₁ ∪ J₂) x := by
  -- Away from the time `b` the union agrees locally with one of the two intervals.
  have hleft {t : ℝ} (ht : t < b) : J₁ =ᶠ[𝓝 t] (J₁ ∪ J₂ : Set ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact ⟨fun h ↦ .inl h, fun h ↦ h.resolve_right fun h' ↦ (hb₂.2 h').not_gt hr⟩
  have hright {t : ℝ} (ht : b < t) : J₂ =ᶠ[𝓝 t] (J₁ ∪ J₂ : Set ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact ⟨fun h ↦ .inr h, fun h ↦ h.resolve_left fun h' ↦ (hb₁.2 h').not_gt hr⟩
  refine ⟨h₁.ordConnected.union h₂.ordConnected ⟨b, hb₁.1, hb₂.1⟩,
    fun t ht ↦ ht.elim (h₁.mem t) (h₂.mem t),
    h₁.locallyLipschitzOn.union_of_isGreatest_of_isLeast h₂.locallyLipschitzOn hb₁ hb₂, ?_⟩
  filter_upwards [h₁.ae_norm_sub_le, h₂.ae_norm_sub_le, Measure.ae_ne volume b]
    with t ht₁ ht₂ htb ht
  rcases lt_or_gt_of_ne htb with h | h
  · rw [← differentiableWithinAt_congr_set (hleft h), ← derivWithin_congr_set (hleft h)]
    exact ht₁ (ht.resolve_right fun h' ↦ (hb₂.2 h').not_gt h)
  · rw [← differentiableWithinAt_congr_set (hright h), ← derivWithin_congr_set (hright h)]
    exact ht₂ (ht.resolve_left fun h' ↦ (hb₁.2 h').not_gt h)

/-! ### Straight causal curves -/

/-- A uniform motion of velocity `w` in `D` is a causal curve if `w` lies in the cones along it. -/
theorem isCausalCurve_add_smul (hJ : J.OrdConnected) (a : ℝ) (y w : E)
    (hD : ∀ t ∈ J, (t, y + (t - a) • w) ∈ D)
    (hw : ∀ t ∈ J, ‖w - (κ (t, y + (t - a) • w)).2‖ ≤ (κ (t, y + (t - a) • w)).1) :
    IsCausalCurve κ D J fun t ↦ y + (t - a) • w := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ y + (t - a) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const a).smul_const w).const_add y
  refine ⟨hJ, hD, ?_, ?_⟩
  · have : ContDiff ℝ 1 fun t : ℝ ↦ y + (t - a) • w := by fun_prop
    exact this.locallyLipschitz.locallyLipschitzOn
  · filter_upwards [hJ.convex.ae_mem_interior] with t hn htJ
    rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hn htJ)), (hd t).deriv]
    exact ⟨(hd t).differentiableAt.differentiableWithinAt, hw t htJ⟩

/-- **Local existence of straight causal curves.** Let `κ = (c, v)` be continuous at `p` within `D`,
and `T` an interval such that `D` is a neighbourhood of `p` within `T × E`. If `‖u - v(p)‖ < c(p)`
then the uniform motion of velocity `u` through `p` is a causal curve in `D` at the times of `T`
close to that of `p`. -/
theorem exists_isCausalCurve_add_smul {T : Set ℝ} (hT : T.OrdConnected)
    (hD : D ∈ 𝓝[T ×ˢ univ] p) (hκ : ContinuousWithinAt κ D p) {u : E}
    (hu : ‖u - (κ p).2‖ < (κ p).1) : ∃ δ > 0,
      IsCausalCurve κ D (T ∩ Icc (p.1 - δ) (p.1 + δ)) fun t ↦ p.2 + (t - p.1) • u := by
  have hline : Tendsto (fun t : ℝ ↦ (t, p.2 + (t - p.1) • u)) (𝓝[T] p.1) (𝓝[T ×ˢ univ] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
      eventually_mem_nhdsWithin.mono fun t ht ↦ ⟨ht, mem_univ _⟩⟩
    have h : Continuous fun t : ℝ ↦ (t, p.2 + (t - p.1) • u) := by fun_prop
    simpa using h.tendsto p.1
  have hcone : ∀ᶠ q in 𝓝[D] p, ‖u - (κ q).2‖ < (κ q).1 :=
    Tendsto.eventually_lt (tendsto_const_nhds.sub hκ.snd).norm hκ.fst hu
  have hev := hline.eventually (Filter.Eventually.and hD (nhdsWithin_le_of_mem hD hcone))
  obtain ⟨δ, hδ, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall T).mem_iff.1 hev
  rw [Real.closedBall_eq_Icc, inter_comm] at hball
  exact ⟨δ, hδ, isCausalCurve_add_smul (hT.inter ordConnected_Icc) _ _ _
    (fun t ht ↦ (hball ht).1) fun t ht ↦ (hball ht).2.le⟩

/-- **Causal segments into the past.** If `D` is a neighbourhood of `p` within the times up to that
of `p`, and `u` lies in the open cone at `p`, then the segment of velocity `u` is a past causal
curve in `D` ending at `p` on some interval `[p.1 - δ, p.1]`. The hypothesis on `D` holds when `D`
is relatively open in `[t₀, ∞) × E`, contains `p`, and `t₀ < p.1`. -/
theorem exists_isPastCausalCurve_add_smul (hD : D ∈ 𝓝[Iic p.1 ×ˢ univ] p)
    (hκ : ContinuousWithinAt κ D p) {u : E} (hu : ‖u - (κ p).2‖ < (κ p).1) : ∃ δ > 0,
      IsPastCausalCurve κ D p (Icc (p.1 - δ) p.1) fun t ↦ p.2 + (t - p.1) • u := by
  obtain ⟨δ, hδ, h⟩ := exists_isCausalCurve_add_smul ordConnected_Iic hD hκ hu
  refine ⟨δ, hδ, h.restrict ordConnected_Icc fun t ht ↦ ⟨ht.2, ht.1, by linarith [ht.2]⟩,
    ⟨⟨by linarith, le_rfl⟩, fun t ht ↦ ht.2⟩, by simp⟩

/-- **Causal segments into the future.** If `D` is a neighbourhood of `p` within the times from that
of `p` on, and `u` lies in the open cone at `p`, then the segment of velocity `u` starting at `p` is
a causal curve in `D` on some interval `[p.1, p.1 + δ]`. The hypothesis on `D` holds when `D` is
relatively open in `[t₀, ∞) × E` and contains `p`. -/
theorem exists_isCausalCurve_Icc_add_smul (hD : D ∈ 𝓝[Ici p.1 ×ˢ univ] p)
    (hκ : ContinuousWithinAt κ D p) {u : E} (hu : ‖u - (κ p).2‖ < (κ p).1) : ∃ δ > 0,
      IsCausalCurve κ D (Icc p.1 (p.1 + δ)) fun t ↦ p.2 + (t - p.1) • u := by
  obtain ⟨δ, hδ, h⟩ := exists_isCausalCurve_add_smul ordConnected_Ici hD hκ hu
  exact ⟨δ, hδ, h.restrict ordConnected_Icc fun t ht ↦ ⟨ht.1, by linarith [ht.1], ht.2⟩⟩

end TauCeti.CompressibleEuler
