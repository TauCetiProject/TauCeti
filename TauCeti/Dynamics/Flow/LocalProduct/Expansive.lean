/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive.Flow
public import TauCeti.Dynamics.Flow.LocalProduct
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Dynamics.Flow.Basic

/-!
# Flows with hyperbolic local product structure are expansive

A flow on a compact metric space with hyperbolic local product structure is Bowen–Walters
expansive (`TauCeti.HasFlowHyperbolicLocalProductStructure.isExpansiveFlow`): if the orbit of `y`,
run through a continuous change of time `s` with `s 0 = 0`, stays close to the orbit of `x` for all
time, then `y` is `x` moved by a short time.

The change of time need not be continuous. In
`TauCeti.HasFlowHyperbolicLocalProductStructure.exists_apply_eq_of_forall_dist_lt` the time lag
`r t = s t - t` may have small jumps, as it does when `y` follows `x` along successive orbit
segments with a small error of time at each junction.

## Proof

At each time `t` the local product structure gives a time shift `v t ∈ [-δ, δ]` and a point `w t`
in the local strong stable set of `g (v t) (g t x)` and the local strong unstable set of
`g (t + r t) y`. By uniqueness of the time shift and of the point at the scale `2 δ`, these data
move along with the flow: `v t - r t` and `g (-(t + r t)) (w t)` are locally constant in `t`, hence
constant. So the lag stays bounded by `2 δ`, and the orbit of `w 0` stays close for all time both to
that of `g (v 0) x`, to which it is forward asymptotic, and to that of `y`, to which it is backward
asymptotic. The exponential contraction makes the three points equal.

## References

* R. Bowen and P. Walters, *Expansive one-parameter flows*, J. Differential Equations 12
  (1972), 180–193.
* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331, for basic sets
  of Axiom A flows.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

open Flow

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- Moving a pair by the flow for a time `s`, of either sign, over which the flow moves no point by
more than `δ / 2`, at most doubles the radius `δ` of its local strong stable set. -/
private theorem apply_mem_localStrongStableSet_two_mul {δ s : ℝ}
    (hη : ∀ u : ℝ, |u| ≤ |s| → ∀ a, dist (g u a) a ≤ δ / 2) {x y : X}
    (hy : y ∈ g.localStrongStableSet x δ) :
    g s y ∈ g.localStrongStableSet (g s x) (2 * δ) := by
  rw [mem_localStrongStableSet_iff] at hy
  have h₀ := hy.1 0 le_rfl
  rw [g.map_zero_apply, g.map_zero_apply] at h₀
  refine (apply_mem_localStrongStableSet_iff s).2 ⟨fun t ht ↦ ?_, hy.2⟩
  rcases le_total 0 t with ht₀ | ht₀
  · linarith [hy.1 t ht₀, dist_nonneg.trans h₀]
  · have ht' : |t| ≤ |s| := by
      rw [abs_of_nonpos ht₀, abs_of_nonpos (ht.trans ht₀)]
      exact neg_le_neg ht
    linarith [dist_triangle4 (g t x) x y (g t y), hη t ht' x, hη t ht' y, dist_comm y (g t y)]

/-- The time shifts `v t` and the local product points `w t` of the orbits of `x` and `y`, the
second run with a time lag `r` without large jumps, move along with the flow: `v t - r t` and
`g (-(t + r t)) (w t)` do not depend on `t`. -/
private theorem phase_sub_lag_eq_and_apply_neg_eq {δ τ e : ℝ} (hτ : 0 < τ)
    (hdisp : ∀ u : ℝ, |u| ≤ τ → ∀ a, dist (g u a) a ≤ δ / 2)
    (huniq : ∀ ⦃x z : X⦄, dist x z < e → ∃! vw : ℝ × X, vw.1 ∈ Icc (-(2 * δ)) (2 * δ) ∧
      vw.2 ∈ g.localStrongStableSet (g vw.1 x) (2 * δ) ∩ g.localStrongUnstableSet z (2 * δ))
    {x y : X} {r : ℝ → ℝ} (hr : ∀ t, ∀ᶠ t' in 𝓝 t, |r t' - r t| ≤ min δ (τ / 2))
    (hxy : ∀ t, dist (g t x) (g (t + r t) y) < e) {v : ℝ → ℝ} {w : ℝ → X}
    (hvw : ∀ t, v t ∈ Icc (-δ) δ ∧ w t ∈ g.localStrongStableSet (g (v t) (g t x)) δ ∩
      g.localStrongUnstableSet (g (t + r t) y) δ) (t t' : ℝ) :
    v t - r t = v t' - r t' ∧ g (-(t + r t)) (w t) = g (-(t' + r t')) (w t') := by
  have hloc : IsLocallyConstant fun t ↦ (v t - r t, g (-(t + r t)) (w t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦ ?_
    filter_upwards [hr t, Metric.closedBall_mem_nhds t (half_pos hτ)] with t' hrt htt'
    rw [le_min_iff] at hrt
    rw [Metric.mem_closedBall, Real.dist_eq] at htt'
    obtain ⟨hv, hws, hwu⟩ := hvw t
    obtain ⟨hv', hws', hwu'⟩ := hvw t'
    have hδ : δ ≤ 2 * δ := by linarith [hv.1.trans hv.2]
    -- the time `σ` that the orbit of `y` runs between the times `t` and `t'`
    set σ := t' + r t' - (t + r t)
    have hσ₀ : ∀ u : ℝ, |u| ≤ |σ| → ∀ a, dist (g u a) a ≤ δ / 2 := fun u hu ↦ hdisp u <| by
      refine hu.trans ?_
      rw [show σ = (t' - t) + (r t' - r t) by ring]
      exact (abs_add_le _ _).trans (by linarith [hrt.2])
    have hs := apply_mem_localStrongStableSet_two_mul hσ₀ hws
    have hu := apply_mem_localStrongStableSet_two_mul (g := g.reverse) (s := -σ)
      (fun u hu a ↦ by
        rw [reverse_apply]
        exact hσ₀ (-u) (by rwa [abs_neg, ← abs_neg σ]) a)
      ((localStrongStableSet_reverse (g := g)).symm ▸ hwu)
    rw [localStrongStableSet_reverse, reverse_apply, reverse_apply, neg_neg, ← g.map_add,
      show σ + (t + r t) = t' + r t' by ring] at hu
    rw [← g.map_add, ← g.map_add,
      show σ + v t + t = v t + (r t' - r t) + t' by ring, g.map_add] at hs
    have hshift : v t + (r t' - r t) ∈ Icc (-(2 * δ)) (2 * δ) := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hrt.1
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have heq := (huniq (hxy t')).unique (y₁ := (v t', w t')) (y₂ := (v t + (r t' - r t), g σ (w t)))
      ⟨⟨by linarith [hv'.1], hv'.2.trans hδ⟩, localStrongStableSet_mono hδ hws',
        localStrongUnstableSet_mono hδ hwu'⟩ ⟨hshift, hs, hu⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 heq
    refine Prod.ext ?_ ?_
    · simp only at h₁ ⊢
      linarith
    · simp only at h₂ ⊢
      rw [h₂, ← g.map_add]
      congr 1
      ring
  exact Prod.ext_iff.1 (hloc.apply_eq_of_preconnectedSpace t t')

/-- If the time shifts `v t` and the local product points `w t` of the orbits of `x` and `y` move
along with the flow, then `y` is `x` moved by `v 0`: both are linked through `w 0`, whose orbit
stays close for all time to that of `g (v 0) x`, and is forward asymptotic to it, and to that of
`y`, and is backward asymptotic to it. -/
private theorem eq_apply_of_phase_sub_lag_eq {δ δs κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c)
    (hs : ∀ ⦃x y : X⦄, y ∈ g.localStrongStableSet x δs →
      ∀ t : ℝ, 0 ≤ t → dist (g t x) (g t y) ≤ c * Real.exp (-(κ * t)) * dist x y)
    (hu : ∀ ⦃x y : X⦄, y ∈ g.localStrongUnstableSet x δs →
      ∀ t : ℝ, 0 ≤ t → dist (g (-t) x) (g (-t) y) ≤ c * Real.exp (-(κ * t)) * dist x y)
    (hδ : δ ≤ δs / 2) (hdisp : ∀ u : ℝ, |u| ≤ 2 * δ → ∀ a, dist (g u a) a ≤ δs / 4)
    {x y : X} {r : ℝ → ℝ} (hr₀ : r 0 = 0) {v : ℝ → ℝ} {w : ℝ → X}
    (hvw : ∀ t, v t ∈ Icc (-δ) δ ∧ w t ∈ g.localStrongStableSet (g (v t) (g t x)) δ ∩
      g.localStrongUnstableSet (g (t + r t) y) δ)
    (hv : ∀ t, v t - r t = v 0) (hw : ∀ t, w t = g (t + r t) (w 0)) : y = g (v 0) x := by
  obtain ⟨hv₀, hws₀, hwu₀⟩ := hvw 0
  simp only [hr₀, add_zero, g.map_zero_apply] at hws₀ hwu₀
  -- closeness of two orbits at the times `t + r t` gives closeness at all times
  have hall {a b : X} (hab : ∀ t, dist (g (t + r t) a) (g (t + r t) b) ≤ δ) (t : ℝ) :
      dist (g t a) (g t b) ≤ δs := by
    have hlag : |-r t| ≤ 2 * δ := by
      have h₁ := hv t
      have h₂ := (hvw t).1
      rw [abs_neg]
      exact abs_le.2 ⟨by linarith [h₂.1, hv₀.2], by linarith [h₂.2, hv₀.1]⟩
    have hback (a : X) : g t a = g (-r t) (g (t + r t) a) := by
      rw [← g.map_add]
      congr 1
      ring
    rw [hback a, hback b]
    linarith [dist_triangle4 (g (-r t) (g (t + r t) a)) (g (t + r t) a) (g (t + r t) b)
      (g (-r t) (g (t + r t) b)), hdisp _ hlag (g (t + r t) a), hdisp _ hlag (g (t + r t) b),
      hab t, dist_comm (g (t + r t) b) (g (-r t) (g (t + r t) b))]
  have hstable : g (v 0) x = w 0 := by
    refine eq_of_dist_le_forall_time_of_contraction hκ hc hs
      (hall fun t ↦ ?_) (mem_localStrongStableSet_iff.1 hws₀).2
    have h := (mem_localStrongStableSet_iff.1 (hvw t).2.1).1 0 le_rfl
    rwa [g.map_zero_apply, g.map_zero_apply, hw t, ← g.map_add,
      show v t + t = t + r t + v 0 by linarith [hv t], g.map_add] at h
  have hunstable : y = w 0 := by
    refine eq_of_dist_le_forall_time_of_contraction (g := g.reverse) (δ := δs) hκ
      hc (fun a b hb t ht ↦ ?_) (fun t ↦ ?_) ?_
    · rw [localStrongStableSet_reverse] at hb
      simpa only [reverse_apply] using hu hb t ht
    · rw [reverse_apply, reverse_apply]
      refine hall (fun t ↦ ?_) (-t)
      have h := (mem_localStrongUnstableSet_iff.1 (hvw t).2.2).1 0 le_rfl
      rwa [neg_zero, g.map_zero_apply, g.map_zero_apply, hw t] at h
    · simpa only [reverse_apply] using (mem_localStrongUnstableSet_iff.1 hwu₀).2
  exact hunstable.trans hstable.symm

/-- **Expansivity with a discontinuous change of time.** Let `g` be a flow on a compact space with
hyperbolic local product structure. If the orbit of `y`, run with a time lag `r` that vanishes at
time `0` and has only small jumps, stays close to the orbit of `x` for all time, then `y` is `x`
moved by a short time. -/
theorem exists_apply_eq_of_forall_dist_lt [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {ε : ℝ} (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ (x y : X) (r : ℝ → ℝ), r 0 = 0 →
      (∀ t, ∀ᶠ t' in 𝓝 t, |r t' - r t| ≤ α) → (∀ t, dist (g t x) (g (t + r t) y) < α) →
        ∃ u : ℝ, |u| < ε ∧ y = g u x := by
  obtain ⟨δ₀, hδ₀, hbr⟩ := h.existsUnique_phase_point
  obtain ⟨δs, hδs, κ, hκ, c, hc, hs, hu⟩ := h.contraction
  have hdisp {η : ℝ} (hη : 0 < η) :
      ∃ τ > (0 : ℝ), ∀ u : ℝ, |u| ≤ τ → ∀ a, dist (g u a) a ≤ η := by
    obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendstoUniformly_iff.1 (g.tendstoUniformly_nhds 0) η hη)
    refine ⟨τ / 2, half_pos hτ, fun u hu a ↦ ?_⟩
    have := hball (y := u) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) a
    rw [g.map_zero_apply, dist_comm] at this
    exact this.le
  -- the scale `δ`, small enough for the lag, at most `2 δ`, to move points by at most `δs / 4`
  obtain ⟨τ₁, hτ₁, hdisp₁⟩ := hdisp (η := δs / 4) (by positivity)
  obtain ⟨δ, hδ, hδle⟩ := exists_between (show 0 < min (min (δ₀ / 2) (τ₁ / 2)) (min (δs / 2) ε) by
    positivity)
  simp only [lt_min_iff] at hδle
  obtain ⟨⟨hδδ₀, hδτ₁⟩, hδδs, hδε⟩ := hδle
  obtain ⟨τ, hτ, hdisp₂⟩ := hdisp (half_pos hδ)
  obtain ⟨e₁, he₁, hprod⟩ := hbr δ ⟨hδ, by linarith⟩
  obtain ⟨e₂, he₂, huniq⟩ := hbr (2 * δ) ⟨by positivity, by linarith⟩
  refine ⟨min (min e₁ e₂) (min δ (τ / 2)), by positivity, fun x y r hr₀ hr hxy ↦ ?_⟩
  have hvw (t : ℝ) := (hprod ((hxy t).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).exists
  choose vw hvw using hvw
  have hconst (t : ℝ) := phase_sub_lag_eq_and_apply_neg_eq hτ hdisp₂ huniq
    (fun t ↦ (hr t).mono fun _ h ↦ h.trans (min_le_right _ _))
    (fun t ↦ (hxy t).trans_le ((min_le_left _ _).trans (min_le_right _ _))) hvw t 0
  simp only [hr₀, sub_zero, add_zero, neg_zero, g.map_zero_apply] at hconst
  exact ⟨(vw 0).1, (abs_le.2 (hvw 0).1).trans_lt hδε,
    eq_apply_of_phase_sub_lag_eq (v := fun t ↦ (vw t).1) (w := fun t ↦ (vw t).2) hκ
      (zero_le_one.trans hc) hs hu hδδs.le (fun u hu ↦ hdisp₁ u (hu.trans (by linarith))) hr₀ hvw
      (fun t ↦ (hconst t).1) fun t ↦ by rw [← (hconst t).2, g.map_apply_map_neg]⟩

/-- **Expansivity.** A flow on a compact metric space with hyperbolic local product structure is
Bowen–Walters expansive. -/
theorem isExpansiveFlow [CompactSpace X] (h : HasFlowHyperbolicLocalProductStructure g) :
    IsExpansiveFlow g := by
  refine isExpansiveFlow_iff.2 fun ε hε ↦ ?_
  obtain ⟨α, hα, hexp⟩ := h.exists_apply_eq_of_forall_dist_lt hε
  refine ⟨α, hα, fun x y s hs hs₀ hxy ↦ hexp x y (fun t ↦ s t - t) (by simp [hs₀]) (fun t ↦ ?_)
    fun t ↦ by simpa using hxy t⟩
  filter_upwards [(hs.sub continuous_id).continuousAt.eventually (Metric.closedBall_mem_nhds _ hα)]
    with t' ht'
  exact ht'

end TauCeti.HasFlowHyperbolicLocalProductStructure
