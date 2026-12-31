/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Topology.JordanCurve.Interval
import Mathlib.Algebra.Field.Periodic

/-!
# Fixed points, small returns and the three orbit types of a continuous flow

A point `x` is a *fixed point* of a flow `ϕ` when `ϕ t x = x` for every time `t`. For a flow on a
Hausdorff space the fixed points form a closed set (`Flow.isClosed_setOf_forall_apply_eq`), which
is finite if the space is compact and the fixed points are isolated from each other
(`Flow.finite_setOf_forall_apply_eq`). When the time group is connected, as `ℝ` is, a point is fixed
as soon as it is fixed at all times near `0`
(`Flow.forall_apply_eq_self_iff_eventually_nhds_zero`).

For a real flow on a Hausdorff space, a point `p` that is not fixed has **no small returns**
(`Flow.exists_forall_apply_ne_of_not_fixed`): there are a neighbourhood `U` of `p` and `T > 0`
such that `ϕ t y ≠ y` whenever `y ∈ U` and `0 < t ≤ T`. Otherwise there would be points `y`
arbitrarily close to `p` returning at arbitrarily small times `s > 0`. Writing a time `t` as an
integer multiple of `s` plus a remainder `r ∈ [0, s)` gives `ϕ t y = ϕ r y`, which tends to `p`
while `ϕ t y` tends to `ϕ t p`; so `p` would be fixed.

Every point of a real flow on a `T₁` space has exactly one of three **orbit types**
(`Flow.forall_apply_eq_or_minimalPeriod_pos_or_orbit_injective`): it is fixed; or it is periodic,
with positive minimal period `T`, in which case `t ↦ ϕ t x` is injective on `[0, T)`
(`Flow.injOn_Ico_minimalPeriod`) and traces its orbit on `[0, T]`
(`Flow.image_Icc_minimalPeriod`); or `t ↦ ϕ t x` is injective on all of `ℝ`. The types exclude
each other: the orbit map is injective exactly when the periods are trivial
(`Flow.orbit_injective_iff_periods_eq_bot`), which for a point that is not fixed means that the
minimal period vanishes (`Flow.orbit_injective_iff_minimalPeriod_eq_zero`). On a Hausdorff space
the orbit of a periodic point is a Jordan curve (`Flow.isJordanCurve_orbit`); in the
Poincaré–Bendixson theory the sides of such curves trap orbits.

## Main results

* `Flow.isClosed_setOf_forall_apply_eq`: the fixed points form a closed set.
* `Flow.finite_setOf_forall_apply_eq`: on a compact space, isolated fixed points are finite in
  number.
* `Flow.forall_apply_eq_self_iff_eventually_nhds_zero`: for a connected group of times, being fixed
  is a local condition at time `0`.
* `Flow.eventually_apply_ne_of_not_fixed`, `Flow.exists_forall_apply_ne_of_not_fixed`: no small
  returns near a point that is not fixed.
* `Flow.injOn_Ico_minimalPeriod`, `Flow.image_Icc_minimalPeriod`: a periodic orbit is traced
  exactly once by the times `[0, T)`.
* `Flow.orbit_injective_iff_periods_eq_bot`, `Flow.orbit_injective_iff_minimalPeriod_eq_zero`,
  `Flow.forall_apply_eq_or_minimalPeriod_pos_or_orbit_injective`: the three orbit types.
* `Flow.isJordanCurve_orbit`: periodic orbits are Jordan curves.

## References

* K. Ciesielski, *The Poincaré–Bendixson theorem: from Poincaré to the XXIst century*,
  Cent. Eur. J. Math. 10 (2012), 2110–2128.
* O. Hájek, *Dynamical Systems in the Plane*, Academic Press, 1968.
-/

public section

open Set Filter Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α]

/-! ### Fixed points -/

section FixedPoints

variable {τ : Type*} [TopologicalSpace τ]

/-- The fixed points of a flow on a Hausdorff space form a closed set. -/
theorem isClosed_setOf_forall_apply_eq [T2Space α] [AddZero τ] (ϕ : Flow τ α) :
    IsClosed {x | ∀ t, ϕ t x = x} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_eq (ϕ.continuous_toFun t) continuous_id

/-- **Isolated fixed points are finite in number.** If every fixed point of a flow on a compact
Hausdorff space has a neighbourhood containing no other fixed point, then there are finitely many
fixed points. -/
theorem finite_setOf_forall_apply_eq [T2Space α] [CompactSpace α] [AddZero τ] (ϕ : Flow τ α)
    (h : ∀ x, (∀ t, ϕ t x = x) → ∀ᶠ y in 𝓝 x, (∀ t, ϕ t y = y) → y = x) :
    {x | ∀ t, ϕ t x = x}.Finite :=
  ϕ.isClosed_setOf_forall_apply_eq.isCompact.finite (.of_nhdsWithin fun x hx ↦
    le_pure_iff.2 (eventually_nhdsWithin_iff.2 (h x hx)))

/-- For a connected group of times, a point is fixed if and only if it is fixed at all times near
`0`. -/
theorem forall_apply_eq_self_iff_eventually_nhds_zero [AddGroup τ] [SeparatelyContinuousAdd τ]
    [ConnectedSpace τ] (ϕ : Flow τ α) {x : α} :
    (∀ t, ϕ t x = x) ↔ ∀ᶠ t in 𝓝 0, ϕ t x = x := by
  refine ⟨Eventually.of_forall, fun h t ↦ ?_⟩
  -- The periods form a subgroup which is a neighbourhood of `0`, hence open and closed.
  have hmem : (ϕ.periods x : Set τ) ∈ 𝓝 0 := mem_of_superset h fun t ht ↦ ϕ.mem_periods.2 ht
  have hopen := (ϕ.periods x).isOpen_of_mem_nhds hmem
  have huniv := (IsClopen.eq_univ ⟨(ϕ.periods x).isClosed_of_isOpen hopen, hopen⟩
    ⟨0, (ϕ.periods x).zero_mem⟩)
  exact ϕ.mem_periods.1 (SetLike.mem_coe.1 (huniv ▸ mem_univ t))

end FixedPoints

/-! ### No small returns -/

variable (ϕ : Flow ℝ α) {x : α}

/-- **No small returns**, filter form. If `p` is not a fixed point of a real flow on a Hausdorff
space, then `ϕ t y ≠ y` for all small enough positive times `t` and all `y` close enough to `p`. -/
theorem eventually_apply_ne_of_not_fixed [T2Space α] {p : α} (hp : ∃ t, ϕ t p ≠ p) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p, ϕ q.1 q.2 ≠ q.2 := by
  obtain ⟨t, ht⟩ := hp
  by_contra h
  rw [not_eventually] at h
  simp only [ne_eq, not_not] at h
  -- Along the pairs `(s, y)` with `s > 0` small, `y` near `p` and `ϕ s y = y`, the point `ϕ t y`
  -- equals `ϕ r y` for the remainder `r ∈ [0, s)` of `t` modulo `s`.
  set l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p ⊓ 𝓟 {q : ℝ × α | ϕ q.1 q.2 = q.2}
  have : l.NeBot := frequently_iff_neBot.1 h
  have hl : l ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p := inf_le_left
  obtain ⟨hfst, hpos⟩ := tendsto_nhdsWithin_iff.1 (tendsto_fst.mono_left hl)
  have hsnd : Tendsto Prod.snd l (𝓝 p) := tendsto_snd.mono_left hl
  have hret : ∀ᶠ q in l, ϕ q.1 q.2 = q.2 := mem_inf_of_right (mem_principal_self _)
  set r : ℝ × α → ℝ := fun q ↦ Int.fract (t / q.1) * q.1
  have hr : Tendsto r l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfst
      (hpos.mono fun q hq ↦ mul_nonneg (Int.fract_nonneg _) hq.le)
      (hpos.mono fun q hq ↦ mul_le_of_le_one_left hq.le (Int.fract_lt_one _).le)
  have heq : ∀ᶠ q in l, ϕ t q.2 = ϕ (r q) q.2 := (hpos.and hret).mono fun q ⟨hq, hq'⟩ ↦ by
    have hn : ⌊t / q.1⌋ • q.1 ∈ ϕ.periods q.2 := (ϕ.periods q.2).zsmul_mem (ϕ.mem_periods.2 hq') _
    have ht' : t = r q + ⌊t / q.1⌋ • q.1 := by
      have hq₀ : q.1 ≠ 0 := (mem_Ioi.1 hq).ne'
      simp only [r, Int.fract, zsmul_eq_mul]
      field_simp
      ring
    conv_lhs => rw [ht', ϕ.map_add, ϕ.mem_periods.1 hn]
  have hlim₁ : Tendsto (fun q ↦ ϕ (r q) q.2) l (𝓝 p) := by
    simpa [Function.comp_def, ϕ.map_zero_apply] using
      (ϕ.cont'.tendsto (0, p)).comp (hr.prodMk_nhds hsnd)
  have hlim₂ : Tendsto (fun q ↦ ϕ t q.2) l (𝓝 (ϕ t p)) :=
    ((ϕ.continuous_toFun t).tendsto p).comp hsnd
  exact ht (tendsto_nhds_unique (hlim₂.congr' heq) hlim₁)

/-- **No small returns.** If `p` is not a fixed point of a real flow on a Hausdorff space, there
are a neighbourhood `U` of `p` and a time `T > 0` such that no point of `U` returns to itself at a
time in `(0, T]`. -/
theorem exists_forall_apply_ne_of_not_fixed [T2Space α] {p : α} (hp : ∃ t, ϕ t p ≠ p) :
    ∃ U ∈ 𝓝 p, ∃ T > 0, ∀ y ∈ U, ∀ t ∈ Ioc 0 T, ϕ t y ≠ y := by
  obtain ⟨S, hS, U, hU, hSU⟩ := eventually_prod_iff.1 (ϕ.eventually_apply_ne_of_not_fixed hp)
  obtain ⟨T, hT, hTS⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hS
  exact ⟨{y | U y}, hU, T, hT, fun y hy t htT ↦ hSU (hTS htT) hy⟩

/-! ### The three orbit types -/

/-- The orbit map `t ↦ ϕ t x` of a flow by a group is injective exactly when `x` has no period
other than `0`. -/
theorem orbit_injective_iff_periods_eq_bot {τ : Type*} [TopologicalSpace τ] [AddGroup τ]
    (ψ : Flow τ α) {x : α} : Function.Injective (fun t ↦ ψ t x) ↔ ψ.periods x = ⊥ := by
  refine ⟨fun h ↦ (AddSubgroup.eq_bot_iff_forall _).2 fun t ht ↦ h ?_, fun h s t hst ↦ ?_⟩
  · simpa [ψ.map_zero_apply] using ψ.mem_periods.1 ht
  · have hmem : -t + s ∈ ψ.periods x := by
      rw [ψ.mem_periods, ψ.map_add]
      simp only at hst
      rw [hst, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
    rw [h, AddSubgroup.mem_bot, neg_add_eq_zero] at hmem
    exact hmem.symm

/-- The trajectory of every point is periodic with its minimal period (which may be `0`). -/
theorem periodic_minimalPeriod (x : α) :
    Function.Periodic (fun t ↦ ϕ t x) (ϕ.minimalPeriod x) := fun t ↦ by
  simp only [ϕ.map_add, apply_minimalPeriod]

/-- The trajectory of a point is injective on `[0, T)`, where `T` is its minimal period. -/
theorem injOn_Ico_minimalPeriod (x : α) :
    InjOn (fun t ↦ ϕ t x) (Ico 0 (ϕ.minimalPeriod x)) := by
  -- A return at a time `0 < u - s < T` would contradict the minimality of `T`.
  have key : ∀ s ∈ Ico 0 (ϕ.minimalPeriod x), ∀ u ∈ Ico 0 (ϕ.minimalPeriod x),
      ϕ s x = ϕ u x → s < u → False := fun s hs u hu hsu hlt ↦ by
    have hret : ϕ (u - s) (ϕ s x) = ϕ s x := by rw [← ϕ.map_add, sub_add_cancel, hsu]
    rw [← mem_periods, periods_apply, mem_periods] at hret
    have := ϕ.minimalPeriod_le hret (sub_pos.2 hlt)
    linarith [hs.1, hu.2]
  intro s hs u hu hsu
  rcases lt_trichotomy s u with h | h | h
  · exact (key s hs u hu hsu h).elim
  · exact h
  · exact (key u hu s hs hsu.symm h).elim

/-- A point of positive minimal period `T` traces its whole orbit at the times `[0, T]`. -/
theorem image_Icc_minimalPeriod (hx : 0 < ϕ.minimalPeriod x) :
    (fun t ↦ ϕ t x) '' Icc 0 (ϕ.minimalPeriod x) = orbit ϕ x := by
  simpa [orbit_eq_range] using (ϕ.periodic_minimalPeriod x).image_Icc hx 0

/-- For a point that is not fixed, the orbit map `t ↦ ϕ t x` is injective exactly when the minimal
period vanishes, that is, when the point is not periodic. -/
theorem orbit_injective_iff_minimalPeriod_eq_zero [T1Space α] (hx : ∃ t, ϕ t x ≠ x) :
    Function.Injective (fun t ↦ ϕ t x) ↔ ϕ.minimalPeriod x = 0 := by
  rw [orbit_injective_iff_periods_eq_bot, ϕ.periods_eq_zmultiples_minimalPeriod hx,
    AddSubgroup.zmultiples_eq_bot]

/-- **The three orbit types.** Every point of a real flow on a `T₁` space is fixed, or periodic
with positive minimal period, or has an injective trajectory. The three cases exclude each other
(`Flow.minimalPeriod_eq_zero_of_forall_apply_eq`, `Flow.orbit_injective_iff_periods_eq_bot`,
`Flow.orbit_injective_iff_minimalPeriod_eq_zero`). -/
theorem forall_apply_eq_or_minimalPeriod_pos_or_orbit_injective [T1Space α] (x : α) :
    (∀ t, ϕ t x = x) ∨ 0 < ϕ.minimalPeriod x ∨ Function.Injective (fun t ↦ ϕ t x) := by
  by_cases hx : ∀ t, ϕ t x = x
  · exact Or.inl hx
  simp only [not_forall] at hx
  rcases (ϕ.minimalPeriod_nonneg x).lt_or_eq with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((ϕ.orbit_injective_iff_minimalPeriod_eq_zero hx).2 h.symm))

/-- **Periodic orbits are Jordan curves.** The orbit of a point of positive minimal period under a
real flow on a Hausdorff space is homeomorphic to a circle. -/
theorem isJordanCurve_orbit [T2Space α] (hx : 0 < ϕ.minimalPeriod x) :
    TauCeti.IsJordanCurve (orbit ϕ x) := by
  rw [← ϕ.image_Icc_minimalPeriod hx]
  refine TauCeti.isJordanCurve_image_Icc hx (ϕ.continuous_eval_const x).continuousOn ?_
    (ϕ.injOn_Ico_minimalPeriod x)
  simp [ϕ.map_zero_apply]

end Flow
