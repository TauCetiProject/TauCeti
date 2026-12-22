/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Flow
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Dynamics.Flow.Basic

/-!
# Hyperbolic local product structure for flows

Local strong stable and unstable sets record bounded separation and asymptotic convergence in
the corresponding time direction. A flow with hyperbolic local product structure has unique
small time shifts giving local intersections and uniform exponential contraction on these sets.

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
  rw [mem_localStrongStableSet_iff] at hy
  refine (apply_mem_localStrongStableSet_iff s).2 ⟨fun t ht ↦ ?_, hy.2⟩
  rcases le_total 0 t with h₀ | h₀
  · linarith [hy.1 t h₀]
  · have ht' : |t| ≤ |s| := abs_le_abs_of_nonpos h₀ ht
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

variable {Y : Type*} [MetricSpace Y] {g : Flow ℝ Y}

/-- A forward-asymptotic pair that is uniformly close for all time coincides if the
forward contraction estimate holds at that scale. -/
theorem eq_of_dist_le_forall_time_of_contraction {δ κ c : ℝ} (hκ : 0 < κ)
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
