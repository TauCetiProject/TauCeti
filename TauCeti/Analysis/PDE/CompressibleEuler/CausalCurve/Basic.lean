/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence
import TauCeti.Analysis.Convex.Measure
import TauCeti.Topology.EMetricSpace.Lipschitz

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
  `TauCeti.CompressibleEuler.exists_isCausalCurve_Icc_add_smul`: a velocity in the open cone at `p`
  gives a causal segment which ends at `p`, and one which starts at `p`.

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
    obtain ⟨a, haJ, hat, ha⟩ : ∃ a ∈ J, a ≤ t ∧ ∀ᶠ r in 𝓝[J] t, a ≤ r := by
      by_cases hl : ∃ a ∈ J, a < t
      · obtain ⟨a, haJ, hat⟩ := hl
        exact ⟨a, haJ, hat.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
      · push Not at hl
        exact ⟨t, ht, le_rfl, eventually_mem_nhdsWithin.mono hl⟩
    obtain ⟨b, hbJ, htb, hb⟩ : ∃ b ∈ J, t ≤ b ∧ ∀ᶠ r in 𝓝[J] t, r ≤ b := by
      by_cases hl : ∃ b ∈ J, t < b
      · obtain ⟨b, hbJ, htb⟩ := hl
        exact ⟨b, hbJ, htb.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
      · push Not at hl
        exact ⟨t, ht, le_rfl, eventually_mem_nhdsWithin.mono hl⟩
    obtain ⟨K, s, hs, hK⟩ := (h a haJ b hbJ (hat.trans htb)).locallyLipschitzOn ⟨hat, htb⟩
    exact ⟨K, s, nhdsWithin_le_of_mem (ha.and hb) hs, hK⟩
  · -- Almost every time lies in the interior of a compact subinterval with rational ends.
    have hae : ∀ᵐ t, ∀ q r : ℚ, (q : ℝ) ∈ J → (r : ℝ) ∈ J → (q : ℝ) ≤ r → t ∈ Icc (q : ℝ) r →
        DifferentiableWithinAt ℝ x (Icc (q : ℝ) r) t ∧
          ‖derivWithin x (Icc (q : ℝ) r) t - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1 := by
      simp only [ae_all_iff]
      exact fun q r hq hr hqr ↦ (h q hq r hr hqr).ae_norm_sub_le
    filter_upwards [hae, hJ.convex.ae_mem_interior] with t ht hn htJ
    obtain ⟨l, u, ⟨hlt, htu⟩, hlu⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 (hn htJ))
    obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn hlt
    obtain ⟨r, htr, hru⟩ := exists_rat_btwn htu
    have hq : (q : ℝ) ∈ J := hlu ⟨hlq, hqt.trans htu⟩
    have hr : (r : ℝ) ∈ J := hlu ⟨hlt.trans htr, hru⟩
    have hset : Icc (q : ℝ) r =ᶠ[𝓝 t] J := by
      filter_upwards [Icc_mem_nhds hqt htr] with s hs using
        ⟨fun _ ↦ hJ.out hq hr hs, fun _ ↦ hs⟩
    obtain ⟨hd, hw⟩ := ht q r hq hr (hqt.trans htr).le ⟨hqt.le, htr.le⟩
    exact ⟨(differentiableWithinAt_congr_set hset).1 hd, by rwa [← derivWithin_congr_set hset]⟩

omit [NormedSpace ℝ E] in
/-- A map which is Lipschitz near `b` on a set with greatest element `b` and on a set with least
element `b` is Lipschitz near `b` on their union. -/
private theorem exists_lipschitzOnWith_union {b : ℝ} (h₁ : LocallyLipschitzOn J₁ x)
    (h₂ : LocallyLipschitzOn J₂ x) (hb₁ : IsGreatest J₁ b) (hb₂ : IsLeast J₂ b) :
    ∃ K, ∃ s ∈ 𝓝[J₁ ∪ J₂] b, LipschitzOnWith K x s := by
  obtain ⟨K₁, s₁, hs₁, hK₁⟩ := h₁ hb₁.1
  obtain ⟨K₂, s₂, hs₂, hK₂⟩ := h₂ hb₂.1
  have key {r t : ℝ} (hr : r ∈ s₁ ∩ J₁) (ht : t ∈ s₂ ∩ J₂) :
      dist (x r) (x t) ≤ max K₁ K₂ * dist r t := by
    have hrb := hb₁.2 hr.2
    have hbt := hb₂.2 ht.2
    calc dist (x r) (x t) ≤ dist (x r) (x b) + dist (x b) (x t) := dist_triangle _ _ _
      _ ≤ K₁ * dist r b + K₂ * dist b t := add_le_add
          (hK₁.dist_le_mul _ hr.1 _ (mem_of_mem_nhdsWithin hb₁.1 hs₁))
          (hK₂.dist_le_mul _ (mem_of_mem_nhdsWithin hb₂.1 hs₂) _ ht.1)
      _ ≤ max K₁ K₂ * dist r b + max K₁ K₂ * dist b t := by gcongr <;> simp
      _ = max K₁ K₂ * dist r t := by
        rw [← mul_add]
        simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hrb),
          abs_of_nonpos (sub_nonpos.2 hbt), abs_of_nonpos (sub_nonpos.2 (hrb.trans hbt))]
        ring
  refine ⟨max K₁ K₂, (s₁ ∩ J₁) ∪ (s₂ ∩ J₂), ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · rw [nhdsWithin_union]
    exact union_mem_sup (inter_mem hs₁ self_mem_nhdsWithin) (inter_mem hs₂ self_mem_nhdsWithin)
  · rintro r (hr | hr) t (ht | ht)
    · exact (hK₁.weaken (le_max_left _ _)).dist_le_mul _ hr.1 _ ht.1
    · exact key hr ht
    · rw [dist_comm, dist_comm r]
      exact key ht hr
    · exact (hK₂.weaken (le_max_right _ _)).dist_le_mul _ hr.1 _ ht.1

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
  refine ⟨?_, fun t ht ↦ ht.elim (h₁.mem t) (h₂.mem t), fun t ht ↦ ?_, ?_⟩
  · refine ordConnected_iff.2 fun s hs t ht _ r hr ↦ ?_
    rcases le_total r b with h | h
    · refine .inl (hs.elim (fun hs ↦ h₁.ordConnected.out hs hb₁.1 ⟨hr.1, h⟩) fun hs ↦ ?_)
      exact h.antisymm ((hb₂.2 hs).trans hr.1) ▸ hb₁.1
    · refine .inr (ht.elim (fun ht ↦ ?_) fun ht ↦ h₂.ordConnected.out hb₂.1 ht ⟨h, hr.2⟩)
      exact (hr.2.trans (hb₁.2 ht)).antisymm h ▸ hb₂.1
  · rcases lt_trichotomy t b with h | rfl | h
    · rw [← nhdsWithin_eq_iff_eventuallyEqSet.2 (hleft h)]
      exact h₁.locallyLipschitzOn (ht.resolve_right fun h' ↦ (hb₂.2 h').not_gt h)
    · exact exists_lipschitzOnWith_union h₁.locallyLipschitzOn h₂.locallyLipschitzOn hb₁ hb₂
    · rw [← nhdsWithin_eq_iff_eventuallyEqSet.2 (hright h)]
      exact h₂.locallyLipschitzOn (ht.resolve_left fun h' ↦ (hb₁.2 h').not_gt h)
  · filter_upwards [h₁.ae_norm_sub_le, h₂.ae_norm_sub_le, Measure.ae_ne volume b]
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
is relatively open in `[t₀, ∞) × E` and `t₀ < p.1`. -/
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
