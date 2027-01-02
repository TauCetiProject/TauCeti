/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz.Union
import TauCeti.Topology.Order.Interval.Basic

/-!
# Causal curves of a sound-cone field: concatenation, localisation and straight segments

The causal curves of a cone field `κ = (c, v)` on a subset `D` of the spacetime `ℝ × E` are defined
in `TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic`, which also restricts them to
subintervals (`IsCausalCurve.restrict`). This file has further elementary operations
on them, and the existence of straight causal curves near a point.

## Main results

* `TauCeti.CompressibleEuler.IsCausalCurve.union` and
  `TauCeti.CompressibleEuler.IsPastCausalCurve.exists_union_eqOn`: concatenation of causal curves.
* `TauCeti.CompressibleEuler.IsPastInextendible.inter_Iic`: the part of a past-inextendible curve
  before one of its times is past-inextendible.
* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_forall_exists`: past-inextendible causal
  curves which stay in a complete subset of `D`, for example a compact one, and along which
  `‖v‖ + c` is bounded reach the initial time, if causal curves can be continued into the past from
  every later point of `D`.
* `TauCeti.CompressibleEuler.isCausalCurve_of_forall_Icc`: a curve which is causal on every compact
  subinterval is causal.
* `TauCeti.CompressibleEuler.IsCausalCurve.mono_cone` and
  `TauCeti.CompressibleEuler.IsPastCausalCurve.mono_cone`: causal curves stay causal for wider
  cones.
* `TauCeti.CompressibleEuler.exists_isPastCausalCurve_add_smul` and
  `TauCeti.CompressibleEuler.exists_isCausalCurve_Icc_add_smul`: let the cone field be continuous at
  `p` within `D`. Then a velocity in the open cone at `p` gives a causal segment in `D` which ends
  at `p` if `D` is a neighbourhood of `p` within the times up to that of `p`, and one which starts
  at `p` if `D` is a neighbourhood of `p` within the times from that of `p` on.
* `TauCeti.CompressibleEuler.exists_lt_isPastCausalCurve_Icc`: in particular, where `c > 0` causal
  curves can be continued into the past from the interior points of `D`.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019).
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D D' : Set (ℝ × E)} {p : ℝ × E} {J J₁ J₂ : Set ℝ} {x y : ℝ → E}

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

/-- **Wider cones.** A causal curve stays causal for a cone field whose round cones contain those of
the original field: `(c', v')` contains the cone `(c, v)` when `c + ‖v - v'‖ ≤ c'`. -/
theorem IsCausalCurve.mono_cone {κ' : ℝ × E → ℝ × E} (hx : IsCausalCurve κ D J x)
    (h : ∀ q ∈ D, (κ q).1 + ‖(κ q).2 - (κ' q).2‖ ≤ (κ' q).1) : IsCausalCurve κ' D J x := by
  refine ⟨hx.ordConnected, hx.mem, hx.locallyLipschitzOn, ?_⟩
  filter_upwards [hx.ae_norm_sub_le] with t ht htJ
  obtain ⟨hd, hw⟩ := ht htJ
  refine ⟨hd, (norm_sub_le_norm_sub_add_norm_sub _ (κ (t, x t)).2 _).trans ?_⟩
  linarith [h _ (hx.mem t htJ)]

/-- **Wider cones.** A past causal curve stays a past causal curve for a cone field whose round
cones contain those of the original field: `(c', v')` contains the cone `(c, v)` when
`c + ‖v - v'‖ ≤ c'`. -/
theorem IsPastCausalCurve.mono_cone {κ' : ℝ × E → ℝ × E} {p : ℝ × E}
    (hx : IsPastCausalCurve κ D p J x) (h : ∀ q ∈ D, (κ q).1 + ‖(κ q).2 - (κ' q).2‖ ≤ (κ' q).1) :
    IsPastCausalCurve κ' D p J x :=
  ⟨hx.toIsCausalCurve.mono_cone h, hx.isGreatest, hx.apply_fst⟩

/-- The part of a causal curve in `D` before one of its times `t` is a past causal curve ending at
`(t, x t)`. -/
theorem IsCausalCurve.isPastCausalCurve (hx : IsCausalCurve κ D J x) {t : ℝ} (ht : t ∈ J) :
    IsPastCausalCurve κ D (t, x t) (J ∩ Iic t) x :=
  ⟨hx.restrict (hx.ordConnected.inter ordConnected_Iic) inter_subset_left
    (fun s hs ↦ hx.mem s hs.1) fun _ _ ↦ rfl, ⟨⟨ht, le_rfl⟩, fun _ hs ↦ hs.2⟩, rfl⟩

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

/-- **Concatenation of past causal curves.** Let `x` be a past causal curve on `J` ending at `q`,
and `z` one on `K` ending at `p` which starts at `q`: the least time of `K` is that of `q`, and `z`
passes through `q` at this time. Then some past causal curve on `J ∪ K` ending at `p` agrees with
`x` on `J` and with `z` on `K`. -/
theorem IsPastCausalCurve.exists_union_eqOn {q : ℝ × E} {K : Set ℝ} {z : ℝ → E}
    (hx : IsPastCausalCurve κ D q J x) (hz : IsPastCausalCurve κ D p K z) (hK : IsLeast K q.1)
    (hzq : z q.1 = q.2) :
    ∃ y, IsPastCausalCurve κ D p (J ∪ K) y ∧ EqOn y x J ∧ EqOn y z K := by
  -- Follow `x` up to the time of `q`, and `z` afterwards.
  set y : ℝ → E := fun t ↦ if t ≤ q.1 then x t else z t
  have hyx : EqOn y x J := fun t ht ↦ ite_eq_left (hx.isGreatest.2 ht)
  have hyz : EqOn y z K := (eqOn_ite_le_Ici (hx.apply_fst.trans hzq.symm)).mono hK.2
  have hqp : q.1 ≤ p.1 := hz.isGreatest.2 hK.1
  exact ⟨y, ⟨(hx.toIsCausalCurve.congr hyx).union (hz.toIsCausalCurve.congr hyz) hx.isGreatest hK,
    ⟨.inr hz.isGreatest.1, fun t ht ↦ ht.elim (fun h ↦ (hx.isGreatest.2 h).trans hqp)
      fun h ↦ hz.isGreatest.2 h⟩, (hyz hz.isGreatest.1).trans hz.apply_fst⟩, hyx, hyz⟩

/-- The part of a past-inextendible past causal curve before one of its times `τ` is a
past-inextendible past causal curve ending at `(τ, x τ)`. -/
theorem IsPastInextendible.inter_Iic (hx : IsPastCausalCurve κ D p J x)
    (hinext : IsPastInextendible κ D p J x) {τ : ℝ} (hτ : τ ∈ J) :
    IsPastInextendible κ D (τ, x τ) (J ∩ Iic τ) x := by
  refine isPastInextendible_iff.2 fun J' y hy hsub hyx ↦ ?_
  -- Follow `y` up to the time `τ` and `x` afterwards. This extends `x`, so it lives on `J`.
  obtain ⟨z, hz, hzy, hzx⟩ := hy.exists_union_eqOn
    (hx.restrict (hx.ordConnected.inter ordConnected_Ici) inter_subset_left
      ⟨hx.isGreatest.1, hx.isGreatest.2 hτ⟩ (fun t ht ↦ hx.mem t ht.1) fun _ _ ↦ rfl)
    ⟨⟨hτ, le_rfl⟩, fun _ ht ↦ ht.2⟩ rfl
  have hJ : J' ∪ (J ∩ Ici τ) = J := isPastInextendible_iff.1 hinext _ _ hz
    (fun t ht ↦ (le_total t τ).elim (fun h ↦ .inl (hsub ⟨ht, h⟩)) fun h ↦ .inr ⟨ht, h⟩)
    fun t ht ↦ (le_total t τ).elim (fun h ↦ (hzy (hsub ⟨ht, h⟩)).trans (hyx ⟨ht, h⟩))
      fun h ↦ hzx ⟨ht, h⟩
  exact Subset.antisymm (fun t ht ↦ ⟨hJ ▸ Or.inl ht, hy.isGreatest.2 ht⟩) hsub

/-- **Past-inextendible causal curves reach the initial time.** Let `D` lie in `[t₀, ∞) × E`, and
let every point of `D` after the time `t₀` be the end of a past causal curve in `D` which starts
earlier. A past-inextendible past causal curve in `D` which stays in a complete subset of `D`, for
example a compact one, and along which `‖v‖ + c` is bounded is defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_forall_exists {t₀ : ℝ} (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hext : ∀ q ∈ D, t₀ < q.1 → ∃ a < q.1, ∃ y, IsPastCausalCurve κ D q (Icc a q.1) y)
    (hx : IsPastCausalCurve κ D p J x) (hinext : IsPastInextendible κ D p J x) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hCD : C ⊆ D) (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) : t₀ ∈ J := by
  have hJ₀ : ∀ t ∈ J, t₀ ≤ t := fun t ht ↦ (hD (hx.mem t ht)).1
  have hbelow : BddBelow J := ⟨t₀, hJ₀⟩
  have haJ := hinext.sInf_mem_of_isComplete hx hbelow hC hCD hxC hM
  rcases (hJ₀ _ haJ).eq_or_lt with haeq | halt
  · exact haeq ▸ haJ
  -- After the time `t₀` a causal curve ending at the left end contradicts inextendibility.
  obtain ⟨b, hb, y, hy⟩ := hext _ (hx.mem _ haJ) halt
  obtain ⟨z, hz, -, hzx⟩ := hy.exists_union_eqOn hx ⟨haJ, fun t ht ↦ csInf_le hbelow ht⟩ rfl
  have hbJ := (isPastInextendible_iff.1 hinext _ z hz subset_union_right hzx).subset
    (.inl (left_mem_Icc.2 hb.le))
  exact absurd hb (csInf_le hbelow hbJ).not_gt

/-! ### Straight causal curves -/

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
  have hsub : Icc (p.1 - δ) p.1 ⊆ Iic p.1 ∩ Icc (p.1 - δ) (p.1 + δ) :=
    fun t ht ↦ ⟨ht.2, ht.1, by linarith [ht.2]⟩
  refine ⟨δ, hδ, h.restrict ordConnected_Icc hsub (fun t ht ↦ h.mem t (hsub ht)) fun _ _ ↦ rfl,
    ⟨⟨by linarith, le_rfl⟩, fun t ht ↦ ht.2⟩, by simp⟩

/-- **Continuation into the past.** Let `κ = (c, v)` be continuous at `p` within `D`, with
`c(p) > 0`. If `D` is a neighbourhood of `p` within the times up to that of `p`, for example a
neighbourhood of `p`, then `p` is the end of a past causal curve in `D` which starts earlier. -/
theorem exists_lt_isPastCausalCurve_Icc (hD : D ∈ 𝓝[Iic p.1 ×ˢ univ] p)
    (hκ : ContinuousWithinAt κ D p) (hc : 0 < (κ p).1) :
    ∃ a < p.1, ∃ y, IsPastCausalCurve κ D p (Icc a p.1) y := by
  obtain ⟨δ, hδ, h⟩ := exists_isPastCausalCurve_add_smul hD hκ (u := (κ p).2) (by simpa using hc)
  exact ⟨p.1 - δ, sub_lt_self _ hδ, _, h⟩

/-- **Causal segments into the future.** If `D` is a neighbourhood of `p` within the times from that
of `p` on, and `u` lies in the open cone at `p`, then the segment of velocity `u` starting at `p` is
a causal curve in `D` on some interval `[p.1, p.1 + δ]`. The hypothesis on `D` holds when `D` is
relatively open in `[t₀, ∞) × E` and contains `p`. -/
theorem exists_isCausalCurve_Icc_add_smul (hD : D ∈ 𝓝[Ici p.1 ×ˢ univ] p)
    (hκ : ContinuousWithinAt κ D p) {u : E} (hu : ‖u - (κ p).2‖ < (κ p).1) : ∃ δ > 0,
      IsCausalCurve κ D (Icc p.1 (p.1 + δ)) fun t ↦ p.2 + (t - p.1) • u := by
  obtain ⟨δ, hδ, h⟩ := exists_isCausalCurve_add_smul ordConnected_Ici hD hκ hu
  have hsub : Icc p.1 (p.1 + δ) ⊆ Ici p.1 ∩ Icc (p.1 - δ) (p.1 + δ) :=
    fun t ht ↦ ⟨ht.1, by linarith [ht.1], ht.2⟩
  exact ⟨δ, hδ, h.restrict ordConnected_Icc hsub (fun t ht ↦ h.mem t (hsub ht)) fun _ _ ↦ rfl⟩

end TauCeti.CompressibleEuler
