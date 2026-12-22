/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Flow
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Hyperbolic local product structure for flows

Local strong stable and unstable sets record bounded separation and asymptotic convergence in
the corresponding time direction. A flow with hyperbolic local product structure has unique
small time shifts giving local intersections and uniform exponential contraction on these sets.
The local weak stable set `Flow.localWeakStableSet g x δ` is the union of the images
`g v '' W^s_δ(x)` of the local strong stable set over `|v| ≤ δ`.

On a compact space the structure passes to the reversed flow
(`TauCeti.HasFlowHyperbolicLocalProductStructure.reverse`), with the strong stable and unstable
sets exchanged, and on any space it passes to the time changes `t ↦ g (a * t)`, `a > 0`
(`TauCeti.HasFlowHyperbolicLocalProductStructure.timeChange`), with the rate `κ` replaced by
`a * κ`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*,
  Invent. Math. 29 (1975), 181–202, §1: the local strong stable and unstable sets.
* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*,
  Trans. Amer. Math. Soc. 154 (1971), 377–397: the axioms (A2) and (A3), whose flow
  analogues define hyperbolic local product structure.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- The local strong stable set: the points `y` with `dist (g t x) (g t y) ≤ δ` for all `t ≥ 0`
and `dist (g t x) (g t y) → 0` as `t → ∞`, comparing the two orbits at equal times. -/
def localStrongStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  {y | (∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ δ) ∧
    Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0)}

/-- The local strong unstable set: the points `y` with `dist (g (-t) x) (g (-t) y) ≤ δ` for all
`t ≥ 0` and tending to `0` as `t → ∞`; it is the local strong stable set of the reversed flow. -/
def localStrongUnstableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  g.reverse.localStrongStableSet x δ

variable {g : Flow ℝ X} {x y : X} {δ ε : ℝ}

@[simp]
theorem mem_localStrongStableSet_iff :
    y ∈ g.localStrongStableSet x δ ↔
      (∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0) := Iff.rfl

@[simp]
theorem mem_localStrongUnstableSet_iff :
    y ∈ g.localStrongUnstableSet x δ ↔
      (∀ t : ℝ, 0 ≤ t → dist (g (-t) x) (g (-t) y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g (-t) x) (g (-t) y)) atTop (𝓝 0) := by
  simp only [localStrongUnstableSet, mem_localStrongStableSet_iff, Flow.reverse_apply]

@[simp]
theorem localStrongStableSet_reverse :
    g.reverse.localStrongStableSet x δ = g.localStrongUnstableSet x δ := by
  rw [localStrongUnstableSet]

@[simp]
theorem localStrongUnstableSet_reverse :
    g.reverse.localStrongUnstableSet x δ = g.localStrongStableSet x δ := by
  ext y
  simp only [mem_localStrongUnstableSet_iff, mem_localStrongStableSet_iff, Flow.reverse_apply,
    neg_neg]

theorem mem_localStrongStableSet_comm :
    y ∈ g.localStrongStableSet x δ ↔ x ∈ g.localStrongStableSet y δ := by
  simp only [mem_localStrongStableSet_iff, dist_comm]

theorem mem_localStrongUnstableSet_comm :
    y ∈ g.localStrongUnstableSet x δ ↔ x ∈ g.localStrongUnstableSet y δ := by
  simp only [mem_localStrongUnstableSet_iff, dist_comm]

theorem mem_localStrongStableSet_self (hδ : 0 ≤ δ) :
    x ∈ g.localStrongStableSet x δ := by
  simp [hδ]

theorem mem_localStrongUnstableSet_self (hδ : 0 ≤ δ) :
    x ∈ g.localStrongUnstableSet x δ := by
  simp [hδ]

theorem localStrongStableSet_mono (h : δ ≤ ε) :
    g.localStrongStableSet x δ ⊆ g.localStrongStableSet x ε :=
  fun _ hy ↦ mem_localStrongStableSet_iff.2
    ⟨fun t ht ↦ ((mem_localStrongStableSet_iff.1 hy).1 t ht).trans h,
      (mem_localStrongStableSet_iff.1 hy).2⟩

theorem localStrongUnstableSet_mono (h : δ ≤ ε) :
    g.localStrongUnstableSet x δ ⊆ g.localStrongUnstableSet x ε :=
  localStrongStableSet_mono h

/-- The local weak stable set `W^cs_δ(x)`: the union over `|v| ≤ δ` of the images under the
time-`v` map of the local strong stable set of `x` of radius `δ`. -/
def localWeakStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  ⋃ v ∈ Icc (-δ) δ, g v '' g.localStrongStableSet x δ

@[simp]
theorem mem_localWeakStableSet_iff :
    y ∈ g.localWeakStableSet x δ ↔
      ∃ v ∈ Icc (-δ) δ, g (-v) y ∈ g.localStrongStableSet x δ := by
  simp only [localWeakStableSet, mem_iUnion₂, exists_prop]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, h, g.map_apply_map_neg v y⟩⟩
  rintro ⟨a, ha, rfl⟩
  rwa [g.map_neg_apply_map]

theorem localStrongStableSet_subset_localWeakStableSet (hδ : 0 ≤ δ) :
    g.localStrongStableSet x δ ⊆ g.localWeakStableSet x δ := fun y hy ↦
  mem_localWeakStableSet_iff.2 ⟨0, ⟨neg_nonpos.2 hδ, hδ⟩, by rwa [neg_zero, g.map_zero_apply]⟩

theorem localWeakStableSet_mono (h : δ ≤ ε) :
    g.localWeakStableSet x δ ⊆ g.localWeakStableSet x ε := fun y hy ↦ by
  obtain ⟨v, hv, hvy⟩ := mem_localWeakStableSet_iff.1 hy
  exact mem_localWeakStableSet_iff.2
    ⟨v, Icc_subset_Icc (neg_le_neg h) h hv, localStrongStableSet_mono h hvy⟩

/-- Membership of a pair moved by the flow in the local strong stable set: the bound is required
from time `s` onwards. -/
theorem apply_mem_localStrongStableSet_iff (s : ℝ) :
    g s y ∈ g.localStrongStableSet (g s x) δ ↔
      (∀ t : ℝ, s ≤ t → dist (g t x) (g t y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0) := by
  simp only [mem_localStrongStableSet_iff, ← g.map_add]
  refine and_congr ⟨fun h t ht ↦ ?_, fun h t ht ↦ h _ (le_add_of_nonneg_left ht)⟩ ?_
  · simpa using h (t - s) (sub_nonneg.2 ht)
  · have h := (tendsto_map'_iff (f := fun t : ℝ ↦ dist (g t x) (g t y))
      (g := fun t : ℝ ↦ t + s) (x := atTop) (y := 𝓝 0)).symm
    rwa [map_add_atTop_eq] at h

/-- Membership of a pair moved backwards by the flow in the local strong unstable set: the bound
is required from backward time `s` onwards. -/
theorem apply_neg_mem_localStrongUnstableSet_iff (s : ℝ) :
    g (-s) y ∈ g.localStrongUnstableSet (g (-s) x) δ ↔
      (∀ t : ℝ, s ≤ t → dist (g (-t) x) (g (-t) y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g (-t) x) (g (-t) y)) atTop (𝓝 0) := by
  simpa only [localStrongStableSet_reverse, Flow.reverse_apply] using
    apply_mem_localStrongStableSet_iff (g := g.reverse) (x := x) (y := y) (δ := δ) s

/-- The local strong stable set is carried into itself by the flow in forward time. -/
theorem apply_mem_localStrongStableSet {s : ℝ} (hs : 0 ≤ s)
    (hy : y ∈ g.localStrongStableSet x δ) : g s y ∈ g.localStrongStableSet (g s x) δ :=
  (apply_mem_localStrongStableSet_iff s).2
    ⟨fun t ht ↦ (mem_localStrongStableSet_iff.1 hy).1 t (hs.trans ht),
      (mem_localStrongStableSet_iff.1 hy).2⟩

/-- The local strong unstable set is carried into itself by the flow in backward time. -/
theorem apply_neg_mem_localStrongUnstableSet {s : ℝ} (hs : 0 ≤ s)
    (hy : y ∈ g.localStrongUnstableSet x δ) :
    g (-s) y ∈ g.localStrongUnstableSet (g (-s) x) δ :=
  (apply_neg_mem_localStrongUnstableSet_iff s).2
    ⟨fun t ht ↦ (mem_localStrongUnstableSet_iff.1 hy).1 t (hs.trans ht),
      (mem_localStrongUnstableSet_iff.1 hy).2⟩

/-- Moving a pair by the flow for a time `s`, of either sign, enlarges the radius of the local
strong stable set by at most twice the displacement of the flow over times up to `|s|`. -/
theorem apply_mem_localStrongStableSet_of_dist_le {s η : ℝ}
    (hη : ∀ u : ℝ, |u| ≤ |s| → ∀ a, dist (g u a) a ≤ η) (hy : y ∈ g.localStrongStableSet x δ) :
    g s y ∈ g.localStrongStableSet (g s x) (δ + 2 * η) := by
  have hη₀ : 0 ≤ η := dist_nonneg.trans (hη 0 (by simp) x)
  refine (apply_mem_localStrongStableSet_iff s).2 ⟨fun t ht ↦ ?_, hy.2⟩
  rcases le_total 0 t with h₀ | h₀
  · linarith [hy.1 t h₀]
  · have ht' : |t| ≤ |s| := by
      rw [abs_of_nonpos h₀, abs_of_nonpos (ht.trans h₀)]
      exact neg_le_neg ht
    have h := hy.1 0 le_rfl
    rw [g.map_zero_apply, g.map_zero_apply] at h
    linarith [dist_triangle4 (g t x) x y (g t y), hη t ht' x, hη t ht' y, dist_comm y (g t y)]

/-- Moving a pair by the flow for a time `s`, of either sign, enlarges the radius of the local
strong unstable set by at most twice the displacement of the flow over times up to `|s|`. -/
theorem apply_mem_localStrongUnstableSet_of_dist_le {s η : ℝ}
    (hη : ∀ u : ℝ, |u| ≤ |s| → ∀ a, dist (g u a) a ≤ η) (hy : y ∈ g.localStrongUnstableSet x δ) :
    g s y ∈ g.localStrongUnstableSet (g s x) (δ + 2 * η) := by
  have h := apply_mem_localStrongStableSet_of_dist_le (g := g.reverse) (s := -s) (η := η)
    (fun u hu a ↦ by
      rw [reverse_apply]
      exact hη (-u) (by rwa [abs_neg, ← abs_neg s]) a)
    (by rwa [localStrongStableSet_reverse])
  rwa [localStrongStableSet_reverse, reverse_apply, reverse_apply, neg_neg] at h

/-- The local strong stable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem localStrongStableSet_timeChange {a : ℝ} (ha : 0 < a) :
    (g.timeChange a).localStrongStableSet x δ = g.localStrongStableSet x δ := by
  ext y
  simp only [mem_localStrongStableSet_iff, timeChange_apply]
  refine and_congr ⟨fun h t ht ↦ ?_, fun h t ht ↦ h _ (mul_nonneg ha.le ht)⟩
    ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop ha)⟩
  · simpa [mul_div_cancel₀ t ha.ne'] using h (t / a) (div_nonneg ht ha.le)
  · simpa [Function.comp_def, mul_div_cancel₀ _ ha.ne'] using h.comp (tendsto_id.atTop_div_const ha)

/-- The local strong unstable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem localStrongUnstableSet_timeChange {a : ℝ} (ha : 0 < a) :
    (g.timeChange a).localStrongUnstableSet x δ = g.localStrongUnstableSet x δ := by
  rw [← localStrongStableSet_reverse, reverse_timeChange, localStrongStableSet_timeChange ha,
    localStrongStableSet_reverse]

/-- At a scale where the local strong stable sets contract exponentially, the relation
`y ∈ W^s_δ(x)` is closed: the uniform rate keeps the convergence clause in the limit. -/
theorem isClosed_setOf_mem_localStrongStableSet {κ c : ℝ} (hκ : 0 < κ)
    (hcon : ∀ ⦃x y : X⦄, y ∈ g.localStrongStableSet x δ →
      ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ c * Real.exp (-(κ * t)) * dist x y) :
    IsClosed {p : X × X | p.2 ∈ g.localStrongStableSet p.1 δ} := by
  have hrate (d : ℝ) : Tendsto (fun t : ℝ ↦ c * Real.exp (-(κ * t)) * d) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul c |>.mul_const d
  have heq : {p : X × X | p.2 ∈ g.localStrongStableSet p.1 δ} =
      {p : X × X | ∀ t : ℝ, 0 ≤ t → dist (g t p.1) (g t p.2) ≤ δ ∧
        dist (g t p.1) (g t p.2) ≤ c * Real.exp (-(κ * t)) * dist p.1 p.2} := by
    ext p
    refine ⟨fun hp t ht ↦ ⟨(mem_localStrongStableSet_iff.1 hp).1 t ht, hcon hp t ht⟩, fun hp ↦
      mem_localStrongStableSet_iff.2 ⟨fun t ht ↦ (hp t ht).1, ?_⟩⟩
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ (hrate (dist p.1 p.2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hp t ht).2
  rw [heq]
  simp only [ofPred_forall]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
  have hd : Continuous fun p : X × X ↦ dist (g t p.1) (g t p.2) := by fun_prop
  exact (isClosed_le hd continuous_const).inter (isClosed_le hd (by fun_prop))

/-- At a scale where the local strong unstable sets contract exponentially in backward time, the
relation `y ∈ W^u_δ(x)` is closed. -/
theorem isClosed_setOf_mem_localStrongUnstableSet {κ c : ℝ} (hκ : 0 < κ)
    (hcon : ∀ ⦃x y : X⦄, y ∈ g.localStrongUnstableSet x δ →
      ∀ t : ℝ, 0 ≤ t → dist (g (-t) x) (g (-t) y) ≤ c * Real.exp (-(κ * t)) * dist x y) :
    IsClosed {p : X × X | p.2 ∈ g.localStrongUnstableSet p.1 δ} := by
  simpa only [localStrongStableSet_reverse] using
    isClosed_setOf_mem_localStrongStableSet (g := g.reverse) (δ := δ) hκ
      (by simpa only [localStrongStableSet_reverse, reverse_apply] using hcon)

end Flow

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A fixed-point-free flow has hyperbolic local product structure when, at every small scale
`δ`, close points `x` and `z` have a unique time shift `v ∈ [-δ, δ]` for which the local strong
stable set of `g v x` meets the local strong unstable set of `z`, and, at some scale `δ*`, the
local strong stable and unstable sets contract exponentially, at rate `c * exp (-(κ * t))`, in
their respective time directions. These axioms are the flow analogues of Bowen's (A2) and (A3)
in *Periodic points and measures for Axiom A diffeomorphisms*. -/
structure HasFlowHyperbolicLocalProductStructure (g : Flow ℝ X) : Prop where
  no_fixed_point : ∀ x, ∃ t : ℝ, g t x ≠ x
  gluing : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ),
    ∀ ⦃x z : X⦄, dist x z < e → ∃! v : ℝ, v ∈ Icc (-δ) δ ∧
      (g.localStrongStableSet (g v x) δ ∩ g.localStrongUnstableSet z δ).Nonempty
  contraction : ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ c ≥ (1 : ℝ),
    (∀ ⦃x y : X⦄, y ∈ g.localStrongStableSet x δ →
      ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ c * Real.exp (-(κ * t)) * dist x y) ∧
    (∀ ⦃x y : X⦄, y ∈ g.localStrongUnstableSet x δ →
      ∀ t : ℝ, 0 ≤ t → dist (g (-t) x) (g (-t) y) ≤ c * Real.exp (-(κ * t)) * dist x y)

namespace HasFlowHyperbolicLocalProductStructure

variable {g : Flow ℝ X}

/-- A local product point of `x` and `z` for the reversed flow, at time shift `v`, gives one of `z`
and `x` for the flow, at the same time shift and at a scale enlarged by twice the displacement of
the flow over times up to `|v|`. -/
private theorem inter_nonempty_of_reverse {x z : X} {v δ η : ℝ}
    (hη : ∀ u : ℝ, |u| ≤ |v| → ∀ a, dist (g u a) a ≤ η)
    (h : (g.reverse.localStrongStableSet (g.reverse v x) δ ∩
      g.reverse.localStrongUnstableSet z δ).Nonempty) :
    (g.localStrongStableSet (g v z) (δ + 2 * η) ∩
      g.localStrongUnstableSet x (δ + 2 * η)).Nonempty := by
  obtain ⟨w, hws, hwu⟩ := h
  rw [Flow.localStrongStableSet_reverse, Flow.reverse_apply] at hws
  rw [Flow.localStrongUnstableSet_reverse] at hwu
  refine ⟨g v w, Flow.apply_mem_localStrongStableSet_of_dist_le hη hwu, ?_⟩
  simpa only [g.map_apply_map_neg] using Flow.apply_mem_localStrongUnstableSet_of_dist_le hη hws

/-- On a compact space, the reversed flow of a flow with hyperbolic local product structure has
it, with the local strong stable and unstable sets exchanged. -/
protected theorem reverse [CompactSpace X] (h : HasFlowHyperbolicLocalProductStructure g) :
    HasFlowHyperbolicLocalProductStructure g.reverse where
  no_fixed_point x := (h.no_fixed_point x).imp' (fun t ↦ -t) fun t ht ↦ by
    rwa [Flow.reverse_apply, neg_neg]
  contraction := by
    obtain ⟨δ, hδ, κ, hκ, c, hc, hs, hu⟩ := h.contraction
    refine ⟨δ, hδ, κ, hκ, c, hc, fun x y hy t ht ↦ ?_, fun x y hy t ht ↦ ?_⟩
    · simpa only [Flow.reverse_apply] using
        hu (by rwa [Flow.localStrongStableSet_reverse] at hy) t ht
    · simpa only [Flow.reverse_apply, neg_neg] using
        hs (by rwa [Flow.localStrongUnstableSet_reverse] at hy) t ht
  gluing := by
    obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
    obtain ⟨e₀, he₀, huniq⟩ := hglue δ₀ ⟨hδ₀, le_rfl⟩
    -- uniqueness at scale `δ` comes from the scale `δ₀`, existence from a smaller scale `δ'`
    obtain ⟨τ, hτ, hdisp⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := δ₀ / 3) (by positivity)
    refine ⟨min τ (δ₀ / 3), lt_min hτ (by positivity), fun δ ⟨hδ, hδle⟩ ↦ ?_⟩
    obtain ⟨hδτ, hδδ₀⟩ := le_min_iff.1 hδle
    obtain ⟨τ', hτ', hdisp'⟩ := g.reverse.exists_pos_forall_abs_le_dist_apply_le (η := δ / 3)
      (by positivity)
    set δ' := min τ' (δ / 3)
    have hδ'₀ : 0 < δ' := lt_min hτ' (by positivity)
    have hδ'δ : δ' ≤ δ / 3 := min_le_right _ _
    obtain ⟨e, he, hprod⟩ := hglue δ' ⟨hδ'₀, by linarith⟩
    refine ⟨min e₀ e, lt_min he₀ he, fun x z hxz ↦ ?_⟩
    rw [dist_comm, lt_min_iff] at hxz
    obtain ⟨v, ⟨hv, hw⟩, -⟩ := hprod hxz.2
    have hvδ : v ∈ Icc (-δ) δ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    -- the local product point of `z` and `x` at scale `δ'` gives one for the reversed flow
    have hw' : (g.reverse.localStrongStableSet (g.reverse v x) δ ∩
        g.reverse.localStrongUnstableSet z δ).Nonempty :=
      (inter_nonempty_of_reverse (g := g.reverse) (η := δ / 3)
        (fun u hu ↦ hdisp' u (hu.trans ((abs_le.2 hv).trans (min_le_left _ _))))
        (by rwa [Flow.reverse_reverse])).mono (inter_subset_inter
          (Flow.localStrongStableSet_mono (by linarith))
          (Flow.localStrongUnstableSet_mono (by linarith)))
    have key (v' : ℝ) (hv' : v' ∈ Icc (-δ) δ ∧ (g.reverse.localStrongStableSet (g.reverse v' x) δ ∩
        g.reverse.localStrongUnstableSet z δ).Nonempty) :
        v' ∈ Icc (-δ₀) δ₀ ∧ (g.localStrongStableSet (g v' z) δ₀ ∩
          g.localStrongUnstableSet x δ₀).Nonempty :=
      ⟨⟨by linarith [hv'.1.1], by linarith [hv'.1.2]⟩,
        (inter_nonempty_of_reverse (η := δ₀ / 3)
          (fun u hu ↦ hdisp u (hu.trans ((abs_le.2 hv'.1).trans hδτ))) hv'.2).mono
          (inter_subset_inter (Flow.localStrongStableSet_mono (by linarith))
            (Flow.localStrongUnstableSet_mono (by linarith)))⟩
    exact ⟨v, ⟨hvδ, hw'⟩, fun v' hv' ↦ (huniq hxz.1).unique (key v' hv') (key v ⟨hvδ, hw'⟩)⟩

/-- The time change `t ↦ g (a * t)`, `a > 0`, of a flow with hyperbolic local product structure
has it, with the rate `κ` replaced by `a * κ`. -/
protected theorem timeChange (h : HasFlowHyperbolicLocalProductStructure g) {a : ℝ} (ha : 0 < a) :
    HasFlowHyperbolicLocalProductStructure (g.timeChange a) where
  no_fixed_point x := (h.no_fixed_point x).imp' (fun t ↦ t / a) fun t ht ↦ by
    rwa [Flow.timeChange_apply, mul_div_cancel₀ t ha.ne']
  contraction := by
    obtain ⟨δ, hδ, κ, hκ, c, hc, hs, hu⟩ := h.contraction
    refine ⟨δ, hδ, a * κ, mul_pos ha hκ, c, hc, fun x y hy t ht ↦ ?_, fun x y hy t ht ↦ ?_⟩
    · rw [Flow.localStrongStableSet_timeChange ha] at hy
      rw [Flow.timeChange_apply, mul_assoc a, mul_left_comm a]
      exact hs hy (a * t) (mul_nonneg ha.le ht)
    · rw [Flow.localStrongUnstableSet_timeChange ha] at hy
      rw [Flow.timeChange_apply, mul_neg, mul_assoc a, mul_left_comm a]
      exact hu hy (a * t) (mul_nonneg ha.le ht)
  gluing := by
    obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
    refine ⟨min δ₀ (δ₀ / a), by positivity, fun δ ⟨hδ, hδle⟩ ↦ ?_⟩
    have hδδ₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
    have haδ : a * δ ≤ δ₀ := (le_div_iff₀' ha).1 (hδle.trans (min_le_right _ _))
    -- existence comes from the scale `min δ (a δ)`, uniqueness from the scale `δ₀`
    obtain ⟨e₀, he₀, huniq⟩ := hglue δ₀ ⟨hδ₀, le_rfl⟩
    obtain ⟨e, he, hprod⟩ := hglue (min δ (a * δ))
      ⟨lt_min hδ (mul_pos ha hδ), (min_le_left _ _).trans hδδ₀⟩
    refine ⟨min e₀ e, lt_min he₀ he, fun x z hxz ↦ ?_⟩
    simp only [Flow.localStrongStableSet_timeChange ha, Flow.localStrongUnstableSet_timeChange ha,
      Flow.timeChange_apply]
    obtain ⟨v, ⟨hv, hw⟩, -⟩ := hprod (hxz.trans_le (min_le_right _ _))
    have key (v' : ℝ) (hv' : v' ∈ Icc (-δ) δ ∧
        (g.localStrongStableSet (g (a * v') x) δ ∩ g.localStrongUnstableSet z δ).Nonempty) :
        a * v' ∈ Icc (-δ₀) δ₀ ∧
          (g.localStrongStableSet (g (a * v') x) δ₀ ∩ g.localStrongUnstableSet z δ₀).Nonempty :=
      ⟨⟨by nlinarith [hv'.1.1], by nlinarith [hv'.1.2]⟩, hv'.2.mono (inter_subset_inter
        (Flow.localStrongStableSet_mono hδδ₀) (Flow.localStrongUnstableSet_mono hδδ₀))⟩
    have hva : v / a ∈ Icc (-δ) δ ∧ (g.localStrongStableSet (g (a * (v / a)) x) δ ∩
        g.localStrongUnstableSet z δ).Nonempty := by
      refine ⟨⟨(le_div_iff₀' ha).2 ?_, (div_le_iff₀' ha).2 (hv.2.trans (min_le_right _ _))⟩, ?_⟩
      · linarith [hv.1, min_le_right δ (a * δ)]
      · rw [mul_div_cancel₀ v ha.ne']
        exact hw.mono (inter_subset_inter (Flow.localStrongStableSet_mono (min_le_left _ _))
          (Flow.localStrongUnstableSet_mono (min_le_left _ _)))
    exact ⟨v / a, hva, fun v' hv' ↦ mul_left_cancel₀ ha.ne'
      ((huniq (hxz.trans_le (min_le_left _ _))).unique (key v' hv') (key _ hva))⟩

end HasFlowHyperbolicLocalProductStructure

/-- On a compact space, a flow has hyperbolic local product structure exactly when its reversal
has it. -/
@[simp]
theorem hasFlowHyperbolicLocalProductStructure_reverse_iff [CompactSpace X] {g : Flow ℝ X} :
    HasFlowHyperbolicLocalProductStructure g.reverse ↔ HasFlowHyperbolicLocalProductStructure g :=
  ⟨fun h ↦ by
    have h' := h.reverse
    rwa [Flow.reverse_reverse] at h', .reverse⟩

/-- A flow has hyperbolic local product structure exactly when its time change by `a > 0` has
it. -/
@[simp]
theorem hasFlowHyperbolicLocalProductStructure_timeChange_iff {g : Flow ℝ X} {a : ℝ}
    (ha : 0 < a) : HasFlowHyperbolicLocalProductStructure (g.timeChange a) ↔
      HasFlowHyperbolicLocalProductStructure g :=
  ⟨fun h ↦ by
    have h' := h.timeChange (inv_pos.2 ha)
    rwa [Flow.timeChange_timeChange, mul_inv_cancel₀ ha.ne', Flow.timeChange_one] at h',
    fun h ↦ h.timeChange ha⟩

variable {Y : Type*} [MetricSpace Y] {g : Flow ℝ Y}

/-- A forward-asymptotic pair that is uniformly close for all time coincides if the
forward contraction estimate holds at that scale. -/
private theorem eq_of_dist_le_forall_time_of_contraction {δ κ c : ℝ} (hκ : 0 < κ)
    (hc : 0 ≤ c)
    (hcon : ∀ ⦃x y : Y⦄, y ∈ g.localStrongStableSet x δ →
      ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ c * Real.exp (-(κ * t)) * dist x y)
    {x y : Y} (hclose : ∀ t : ℝ, dist (g t x) (g t y) ≤ δ)
    (hlim : Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0)) : x = y := by
  have hrate : Tendsto (fun t : ℝ ↦ c * Real.exp (-(κ * t)) * δ) atTop (𝓝 0) := by
    have hmul := (tendsto_const_mul_atTop_of_pos hκ).2
      (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).const_mul c
      |>.mul_const δ
  have hbound : ∀ᶠ t : ℝ in atTop, dist x y ≤ c * Real.exp (-(κ * t)) * δ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hy : g (-t) y ∈ g.localStrongStableSet (g (-t) x) δ :=
      (Flow.apply_mem_localStrongStableSet_iff (-t)).2 ⟨fun s _ ↦ hclose s, hlim⟩
    have hb := hcon hy t ht
    have hfactor : 0 ≤ c * Real.exp (-(κ * t)) :=
      mul_nonneg hc (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left (hclose (-t)) hfactor
    rw [g.map_apply_map_neg, g.map_apply_map_neg] at hb
    exact hb.trans hm
  exact dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrate hbound)
    dist_nonneg)

/-- At a radius at most half the contraction scale, the strong stable and unstable
sets intersect in at most one point. -/
theorem subsingleton_localStrongStableSet_inter_localStrongUnstableSet {δ ε κ c : ℝ}
    (hδε : 2 * δ ≤ ε) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hcon : ∀ ⦃x y : Y⦄, y ∈ g.localStrongStableSet x ε →
      ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ c * Real.exp (-(κ * t)) * dist x y)
    (a b : Y) : (g.localStrongStableSet a δ ∩ g.localStrongUnstableSet b δ).Subsingleton := by
  intro x hx y hy
  obtain ⟨hxs, hxl⟩ := Flow.mem_localStrongStableSet_iff.1 hx.1
  obtain ⟨hys, hyl⟩ := Flow.mem_localStrongStableSet_iff.1 hy.1
  have hxu := (Flow.mem_localStrongUnstableSet_iff.1 hx.2).1
  have hyu := (Flow.mem_localStrongUnstableSet_iff.1 hy.2).1
  apply eq_of_dist_le_forall_time_of_contraction hκ hc hcon
  · intro t
    rcases le_total 0 t with ht | ht
    · calc
        dist (g t x) (g t y) ≤ dist (g t x) (g t a) + dist (g t a) (g t y) :=
          dist_triangle _ _ _
        _ ≤ δ + δ := add_le_add (by simpa only [dist_comm] using hxs t ht) (hys t ht)
        _ ≤ ε := by linarith
    · have h := add_le_add (hxu (-t) (neg_nonneg.2 ht)) (hyu (-t) (neg_nonneg.2 ht))
      rw [neg_neg] at h
      calc
        dist (g t x) (g t y) ≤ dist (g t x) (g t b) + dist (g t b) (g t y) :=
          dist_triangle _ _ _
        _ ≤ ε := by rw [dist_comm (g t x)]; linarith
  · refine squeeze_zero' (g := fun t ↦ dist (g t a) (g t x) + dist (g t a) (g t y))
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
    · exact Eventually.of_forall fun t ↦ by
        rw [dist_comm (g t a) (g t x)]
        exact dist_triangle _ _ _
    · simpa using hxl.add hyl

/-- At sufficiently small radii, close points have a unique pair consisting of a
phase shift and a point in the intersection of the shifted strong stable and strong
unstable sets. -/
theorem HasFlowHyperbolicLocalProductStructure.existsUnique_phase_point
    (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ),
      ∀ ⦃x z : Y⦄, dist x z < e → ∃! vw : ℝ × Y, vw.1 ∈ Icc (-δ) δ ∧
        vw.2 ∈ g.localStrongStableSet (g vw.1 x) δ ∩ g.localStrongUnstableSet z δ := by
  obtain ⟨δ₁, hδ₁, hglue⟩ := h.gluing
  obtain ⟨ε, hε, κ, hκ, c, hc, hstable, _⟩ := h.contraction
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by positivity), fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, hprod⟩ := hglue δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  refine ⟨e, he, fun x z hxz ↦ ?_⟩
  obtain ⟨v, ⟨hv, w, hw⟩, hunique⟩ := hprod hxz
  refine ⟨(v, w), ⟨hv, hw⟩, fun (v', w') ⟨hv', hw'⟩ ↦ ?_⟩
  have hvv : v' = v := hunique v' ⟨hv', w', hw'⟩
  subst v'
  have hδε : 2 * δ ≤ ε := by linarith [hδ.2.trans (min_le_right δ₁ (ε / 2))]
  exact Prod.ext rfl
    (subsingleton_localStrongStableSet_inter_localStrongUnstableSet hδε hκ
      (zero_le_one.trans hc) hstable
      (g v x) z hw' hw)

end TauCeti
