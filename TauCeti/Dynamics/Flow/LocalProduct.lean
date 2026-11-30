/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Flow
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Hyperbolic local product structure for flows

Local strong stable and unstable sets record bounded separation and asymptotic convergence in
the corresponding time direction. A flow with hyperbolic local product structure has unique
small time shifts giving local intersections and uniform exponential contraction on these sets.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*,
  Invent. Math. 29 (1975), 181–202, §1.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- Points that stay within `δ` of the forward orbit of `x` and converge to it. -/
def localStrongStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  {y | (∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ δ) ∧
    Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0)}

/-- Points that stay within `δ` of the backward orbit of `x` and converge to it. -/
def localStrongUnstableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  g.reverse.localStrongStableSet x δ

variable {g : Flow ℝ X} {x y : X} {δ ε : ℝ}

theorem mem_localStrongStableSet_iff :
    y ∈ g.localStrongStableSet x δ ↔
      (∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g t x) (g t y)) atTop (𝓝 0) := Iff.rfl

theorem mem_localStrongUnstableSet_iff :
    y ∈ g.localStrongUnstableSet x δ ↔
      (∀ t : ℝ, 0 ≤ t → dist (g (-t) x) (g (-t) y) ≤ δ) ∧
        Tendsto (fun t : ℝ ↦ dist (g (-t) x) (g (-t) y)) atTop (𝓝 0) := Iff.rfl

theorem mem_localStrongStableSet_symm :
    y ∈ g.localStrongStableSet x δ ↔ x ∈ g.localStrongStableSet y δ := by
  simp only [mem_localStrongStableSet_iff, dist_comm]

theorem mem_localStrongUnstableSet_symm :
    y ∈ g.localStrongUnstableSet x δ ↔ x ∈ g.localStrongUnstableSet y δ := by
  simp only [mem_localStrongUnstableSet_iff, dist_comm]

theorem mem_localStrongStableSet_self (hδ : 0 ≤ δ) :
    x ∈ g.localStrongStableSet x δ := by
  simp [mem_localStrongStableSet_iff, hδ]

theorem mem_localStrongUnstableSet_self (hδ : 0 ≤ δ) :
    x ∈ g.localStrongUnstableSet x δ := by
  simp [mem_localStrongUnstableSet_iff, hδ]

theorem localStrongStableSet_mono (h : δ ≤ ε) :
    g.localStrongStableSet x δ ⊆ g.localStrongStableSet x ε :=
  fun _ hy ↦ mem_localStrongStableSet_iff.2
    ⟨fun t ht ↦ ((mem_localStrongStableSet_iff.1 hy).1 t ht).trans h,
      (mem_localStrongStableSet_iff.1 hy).2⟩

theorem localStrongUnstableSet_mono (h : δ ≤ ε) :
    g.localStrongUnstableSet x δ ⊆ g.localStrongUnstableSet x ε :=
  localStrongStableSet_mono h

end Flow

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A fixed-point-free flow has hyperbolic local product structure when small time shifts
give local strong stable and unstable intersections, and strong stable and unstable sets
contract uniformly in their respective time directions. -/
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
private theorem eq_of_dist_le_forall_time_of_contraction {δ κ c : ℝ} (hκ : 0 < κ)
    (hc : 1 ≤ c)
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
    have hy : g (-t) y ∈ g.localStrongStableSet (g (-t) x) δ := by
      apply Flow.mem_localStrongStableSet_iff.2
      refine ⟨fun s _ ↦ ?_, ?_⟩
      · simpa only [g.map_add] using hclose (s + -t)
      · simpa only [Function.comp_def, g.map_add, id_eq] using
          hlim.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    have hb := hcon hy t ht
    have hfactor : 0 ≤ c * Real.exp (-(κ * t)) :=
      mul_nonneg (zero_le_one.trans hc) (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left (hclose (-t)) hfactor
    rw [← g.map_add, ← g.map_add, add_neg_cancel, g.map_zero] at hb
    exact hb.trans hm
  exact dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrate hbound)
    dist_nonneg)

/-- At a radius at most half the contraction scale, the strong stable and unstable
sets intersect in at most one point. -/
theorem subsingleton_localStrongStableSet_inter_localStrongUnstableSet {δ ε κ c : ℝ}
    (hδε : 2 * δ ≤ ε) (hκ : 0 < κ) (hc : 1 ≤ c)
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
    (subsingleton_localStrongStableSet_inter_localStrongUnstableSet hδε hκ hc hstable
      (g v x) z hw' hw)

end TauCeti
