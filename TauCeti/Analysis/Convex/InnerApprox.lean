/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Calculus.BumpFunction.Semiconcavity
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Gauge.Translate

/-!
# Smooth convex inner approximation of a bounded convex set

A bounded convex set `Ω` in a finite-dimensional real normed space is approximated from inside by
sublevel sets `{g < 1}` of smooth convex functions `g : E → ℝ` with nonvanishing derivative on the
level set `{g = 1}`: for every `δ > 0` there is such a `g` with
`{x ∈ Ω | δ < infDist x Ωᶜ} ⊆ {g < 1} ⊆ Ω` (`TauCeti.exists_contDiff_convex_inner_approx`).
So the sets `{g < 1}` are convex open sets whose boundary is a smooth hypersurface, by the
implicit function theorem, and they exhaust the interior of `Ω` as `δ → 0`. This is how an
estimate proved on convex domains with smooth boundary is carried over to an arbitrary convex
domain, for instance Kadlec's `H²` estimate for the Dirichlet problem on convex domains.

The function `g` is a smooth convex majorant, uniformly close to it, of the gauge of the interior
of `Ω` about one of its points; such majorants exist for the gauge of every convex neighbourhood of
`0` (`Convex.exists_contDiff_convexOn_gauge_lt_lt_add`), as shifted mollifications of the gauge.
The gauge is less than one exactly on the interior of `Ω`, and it is at most `R / (R + δ)` at the
points at distance more than `δ` from the complement when `Ω` lies in a closed ball of radius `R`
about the centre (`TauCeti.gauge_preimage_add_sub_le_of_closedBall_subset`); a majorant close
enough to the gauge therefore separates the two sets. Convexity makes the derivative of `g` nonzero
where `g = 1`, since the centre is a point where `g < 1` (`ConvexOn.fderiv_ne_zero_of_lt`).

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Chapter 1 (the
  approximation of convex domains by smooth convex domains, used in Chapter 3).
-/

public section

open Set Metric Topology
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth convex majorants of the gauge.** In a finite-dimensional real normed space, for a
convex neighbourhood `s` of `0` and `η > 0`, there is a smooth convex function `g` with
`gauge s < g < gauge s + η` everywhere. -/
theorem _root_.Convex.exists_contDiff_convexOn_gauge_lt_lt_add {s : Set E} (hc : Convex ℝ s)
    (hs₀ : s ∈ 𝓝 0) {η : ℝ} (hη : 0 < η) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧
      ∀ x, gauge s x < g x ∧ g x < gauge s x + η := by
  obtain ⟨K, hK⟩ := hc.lipschitz_gauge hs₀
  obtain ⟨u, hu, -, hug, hucv⟩ := hK.exists_contDiff_lipschitzWith_dist_lt_convexOn convex_univ
    (hc.convexOn_gauge (absorbent_nhds_zero hs₀)) one_pos (subset_univ _) (half_pos hη)
  refine ⟨fun x ↦ u x + η / 2, hu.add contDiff_const, hucv.add_const _, fun x ↦ ?_⟩
  have := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hug x)
  constructor <;> linarith

/-- **Smooth convex inner approximation.** For a bounded convex set `Ω` in a finite-dimensional
real normed space and `δ > 0`, there is a smooth convex function `g : E → ℝ` with nonvanishing
derivative on the level set `{g = 1}` whose sublevel set `{g < 1}` lies in `Ω` and contains the
points of `Ω` at distance more than `δ` from the complement of `Ω`. -/
theorem exists_contDiff_convex_inner_approx {Ω : Set E} (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧
      (∀ x, g x = 1 → fderiv ℝ g x ≠ 0) ∧
      {x | x ∈ Ω ∧ δ < infDist x Ωᶜ} ⊆ {x | g x < 1} ∧ {x | g x < 1} ⊆ Ω := by
  -- The closed ball of radius `δ` about a point far from the complement lies in the interior.
  have hdeep : ∀ x, δ < infDist x Ωᶜ → closedBall x δ ⊆ interior Ω := fun x hx ↦
    (closedBall_subset_ball hx).trans (interior_maximal ball_infDist_compl_subset isOpen_ball)
  rcases (interior Ω).eq_empty_or_nonempty with hU | ⟨p, hp⟩
  · -- If `Ω` has empty interior, no point is far from the complement, and `g = 2` works.
    refine ⟨fun _ ↦ 2, contDiff_const, convexOn_const _ convex_univ, by norm_num, ?_, ?_⟩
    · rintro x ⟨-, hx⟩
      have := hdeep x hx (mem_closedBall_self hδ.le)
      simp [hU] at this
    · intro x hx
      norm_num at hx
  -- Otherwise, fix `p` in the interior and a radius `R > 0` with `Ω ⊆ closedBall p R`, and let
  -- `g` be a smooth convex majorant, within `δ / (R + δ)`, of the gauge of the interior about `p`.
  obtain ⟨R, hR, hΩR⟩ := hΩb.subset_closedBall_lt 0 p
  set S : Set E := (p + ·) ⁻¹' interior Ω with hS_def
  have hSc : Convex ℝ S := hΩc.interior.translate_preimage_right p
  have hSo : IsOpen S := isOpen_interior.preimage (continuous_const_add p)
  have hS0 : (0 : E) ∈ S := by simpa [hS_def] using hp
  have hη : 0 < δ / (R + δ) := by positivity
  have hη1 : δ / (R + δ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨h, hh, hhc, hlt⟩ := hSc.exists_contDiff_convexOn_gauge_lt_lt_add (hSo.mem_nhds hS0) hη
  set g : E → ℝ := fun x ↦ h (x - p)
  have hgd : ContDiff ℝ ∞ g := hh.comp (contDiff_id.sub contDiff_const)
  have hgc : ConvexOn ℝ univ g := by
    simpa only [preimage_univ, Function.comp_def, neg_add_eq_sub] using hhc.translate_right (-p)
  have hgp : g p < δ / (R + δ) := by
    simpa [g] using (hlt 0).2
  refine ⟨g, hgd, hgc, fun x hx ↦ ?_, ?_, ?_⟩
  · -- `g p < 1 = g x`, so `x` is not a minimum of the convex function `g`.
    refine hgc.fderiv_ne_zero_of_lt (mem_univ x) (mem_univ p) (hgd.differentiable (by simp) x) ?_
    linarith
  · -- Far from the complement the gauge is at most `‖x - p‖ / (‖x - p‖ + δ) ≤ R / (R + δ)`.
    rintro x ⟨hxΩ, hx⟩
    have hxR : ‖x - p‖ ≤ R := by simpa [dist_eq_norm] using hΩR hxΩ
    have hg₀x : gauge S (x - p) ≤ ‖x - p‖ / (‖x - p‖ + δ) :=
      gauge_preimage_add_sub_le_of_closedBall_subset hδ.le (hdeep x hx)
    have hmono : ‖x - p‖ / (‖x - p‖ + δ) ≤ R / (R + δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (x - p)]
    have hsum : R / (R + δ) + δ / (R + δ) = 1 := by
      rw [← add_div, div_self (by positivity)]
    rw [mem_ofPred_eq]
    linarith [(hlt (x - p)).2]
  · -- Below level one the gauge is below one, so the point lies in the interior of `Ω`.
    intro x hx
    have hg₀x : x - p ∈ {v | gauge S v < 1} := (hlt (x - p)).1.trans hx
    rw [setOfPred_gauge_lt_one_eq_self_of_isOpen hSc hS0 hSo, hS_def, mem_preimage,
      add_sub_cancel] at hg₀x
    exact interior_subset hg₀x

end TauCeti
