/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.LeafVariation

/-!
# A return box with stable visits

A clipped radial function equals one on an inner neighborhood and
vanishes outside the local box. The gap between the inner and outer
boundaries controls small translations, including crossings of the
outer boundary. A suitable level set gives a positive return box.
-/

@[expose] public section

open TauCeti MeasureTheory Set Filter MulAction
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι X : Type*} [Group G] [TopologicalSpace G]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] [MulAction G X]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι) (L : LocalBox G X) {r : ℝ}

/-- A clipped radial function supported inside the closed box. -/
noncomputable def bump (r : ℝ) : X → ℝ :=
  L.domain.indicator fun x ↦ max (min (2 - ‖C.coord (L.lift x)‖ / r) 1) 0

theorem bump_mem (r : ℝ) (x : X) : C.bump L r x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ L.domain
  · rw [bump, indicator_of_mem hx]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  · simp [bump, hx]

theorem bump_pos_subset (r : ℝ) : {x | 0 < C.bump L r x} ⊆ L.domain := by
  intro x hx
  by_contra hn
  -- Expand the defining inequality for the support of the bump.
  change 0 < C.bump L r x at hx
  simp [bump, hn] at hx

theorem measurable_bump [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (r : ℝ) : Measurable (C.bump L r) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have h := (C.continuous_coord.measurable.comp L.measurable_lift).norm
  exact (((measurable_const.sub (h.div_const r)).min measurable_const).max
    measurable_const).indicator L.isCompact_domain.isClosed.measurableSet

theorem bump_eq_one_of_small {g : G} (hg : g ∈ L.K) (hr : 0 < r)
    (h : ‖C.coord g‖ < r) : C.bump L r (g • L.center) = 1 := by
  have hmem : g • L.center ∈ L.domain := L.mem_domain.mpr ⟨g, hg, rfl⟩
  rw [bump, indicator_of_mem hmem, L.lift_smul hg, min_eq_right, max_eq_left zero_le_one]
  linarith [(div_lt_one hr).mpr h]

theorem bump_sub_le (hr : 0 < r) {x y : X} (hx : x ∈ L.domain) (hy : y ∈ L.domain) :
    |C.bump L r y - C.bump L r x| ≤
      ‖C.coord (L.lift y) - C.coord (L.lift x)‖ / r := by
  rw [bump, indicator_of_mem hy, indicator_of_mem hx]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, sub_self, abs_zero]
  exact max_le (div_le_div_of_nonneg_right
    (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _) hr.le) (by positivity)

theorem measure_bump_one_ne_zero [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hz : L.center ∈ μ.support) (hk : L.K ∈ 𝓝 1)
    (ho : IsOpenMap (fun g : G ↦ g • L.center)) (hr : 0 < r) :
    μ {x | C.bump L r x = 1} ≠ 0 := by
  apply ((Measure.mem_support_iff_forall _).mp hz _ _).ne'
  have h : {g | ‖C.coord g‖ < r} ∈ 𝓝 (1 : G) :=
    (C.continuous_coord.norm.tendsto 1).eventually_lt_const (by simpa)
  have hm := ho.image_mem_nhds (inter_mem hk h)
  rw [one_smul] at hm
  apply Filter.mem_of_superset hm
  rintro _ ⟨g, ⟨hg, hgr⟩, rfl⟩
  exact C.bump_eq_one_of_small L hg hr hgr

variable [IsTopologicalGroup G]

private theorem exists_bump_radius (hk : L.K ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ U ∈ 𝓝 (1 : G), ∀ w ∈ U, ∀ x : X,
      0 < C.bump L r x → w • x ∈ L.domain ∧ w⁻¹ • x ∈ L.domain := by
  have h : {p : G × G | p.1 * p.2 ∈ L.K} ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨U, hu, W, hw, hmul⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ, hδ, hball⟩ := C.exists_coord_ball hw
  have hi : {w : G | w⁻¹ ∈ U} ∈ 𝓝 1 :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa)
  refine ⟨δ / 2, by positivity, U ∩ {w | w⁻¹ ∈ U}, inter_mem hu hi, ?_⟩
  intro w hwu x hx
  have hdom := C.bump_pos_subset L (δ / 2) hx
  rw [bump, indicator_of_mem hdom, lt_max_iff, lt_min_iff] at hx
  have hlt : ‖C.coord (L.lift x)‖ / (δ / 2) < 2 := by
    linarith [(hx.resolve_right (lt_irrefl _)).1]
  have hwx : L.lift x ∈ W :=
    hball _ (by linarith [(div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hlt])
  have hmem (g : G) (hg : g ∈ U) : g • x ∈ L.domain :=
    L.mem_domain.mpr ⟨g * L.lift x, hmul (a := (g, L.lift x)) ⟨hg, hwx⟩,
      by simp only [mul_smul, (L.lift_spec hdom).2]⟩
  exact ⟨hmem w hwu.1, hmem w⁻¹ hwu.2⟩

variable {V : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V] [MulAction V X]
  {μ : Measure X} {A : ExpandingAction μ V} {F : FullStableAction A G} {a : ℝ}

/-- Choose the radial function with stable variation on the entire space. -/
theorem exists_stable_bump (C : SplitCoordinates F.D E ι) (ha : 0 < a) (ha1 : a < 1)
    (h : C.HasRate a) (hk : L.K ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ StableCoordinateOn A a univ (C.bump L r) := by
  obtain ⟨r, hr, U, hu, hstay⟩ := C.exists_bump_radius L hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  filter_upwards [C.eventually_variation L ha ha1 h hu (mul_pos hr hε)] with v hv
  intro j x _ _
  let w := A.D.symm^[j] v
  by_cases hpos : 0 < C.bump L r x ∨ 0 < C.bump L r (w • x)
  · have hxy : x ∈ L.domain ∧ w • x ∈ L.domain := by
      rcases hpos with hx | hy
      · refine ⟨C.bump_pos_subset L _ hx, ?_⟩
        simpa only [F.action, w] using (hstay _ (hv j).1 _ hx).1
      · refine ⟨?_, C.bump_pos_subset L _ hy⟩
        have he := (hstay _ (hv j).1 _ hy).2
        rwa [← F.action w x, inv_smul_smul] at he
    refine (C.bump_sub_le L hr hxy.1 hxy.2).trans_lt ?_
    rw [div_lt_iff₀ hr, mul_comm _ r, ← mul_assoc]
    exact (hv j).2 x hxy.1 hxy.2
  · have hx := le_antisymm (le_of_not_gt (not_or.mp hpos).1) (C.bump_mem L r x).1
    have hy := le_antisymm (le_of_not_gt (not_or.mp hpos).2) (C.bump_mem L r (w • x)).1
    -- Write the coordinate difference as an absolute value.
    change |C.bump L r (w • x) - C.bump L r x| < _
    rw [hx, hy, sub_zero, abs_zero]
    positivity

end TauCeti.SplitCoordinates
