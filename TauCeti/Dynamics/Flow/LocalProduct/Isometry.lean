/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Dynamics.Flow.LocalProduct
public import TauCeti.Topology.Instances.AddCircle.Flow
import TauCeti.Algebra.AddCircle

/-!
# Hyperbolic local product structure of isometric flows

When every time map of a flow is an isometry, the local strong stable and unstable sets are single
points, so hyperbolic local product structure says that the points near `x` are exactly the points
`g v x` for small `v`, each for a unique small `v`
(`TauCeti.hasFlowHyperbolicLocalProductStructure_iff_of_isometry`). This gives two examples:

* the flow on a circle translating at unit speed, which is the flow on one periodic orbit, has
  hyperbolic local product structure
  (`AddCircle.hasFlowHyperbolicLocalProductStructure_translationFlow`);
* the linear flow `(a, b) ↦ (a + t, b + α t)` on a two-dimensional torus, of any slope `α`, does
  not have it (`AddCircle.not_hasFlowHyperbolicLocalProductStructure_prod`).
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- For a flow by isometries the local strong stable sets are single points. -/
theorem localStrongStableSet_eq_singleton_of_isometry (hg : ∀ t, Isometry (g t)) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : X) : g.localStrongStableSet x δ = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 (mem_localStrongStableSet_self hδ))
  have h := (mem_localStrongStableSet_iff.1 hy).2
  simp only [(hg _).dist_eq] at h
  exact (dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)).symm

/-- For a flow by isometries the local strong unstable sets are single points. -/
theorem localStrongUnstableSet_eq_singleton_of_isometry (hg : ∀ t, Isometry (g t)) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : X) : g.localStrongUnstableSet x δ = {x} := by
  rw [← localStrongStableSet_reverse]
  exact localStrongStableSet_eq_singleton_of_isometry
    (fun t ↦ by rw [coe_reverse_apply]; exact hg (-t)) hδ x

end Flow

namespace TauCeti

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- A flow by isometries has hyperbolic local product structure exactly when it has no fixed point
and, at every small scale `δ`, every point `z` near `x` is `g v x` for a unique `v ∈ [-δ, δ]`. -/
theorem hasFlowHyperbolicLocalProductStructure_iff_of_isometry (hg : ∀ t, Isometry (g t)) :
    HasFlowHyperbolicLocalProductStructure g ↔ (∀ x, ∃ t : ℝ, g t x ≠ x) ∧
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
        ∃! v : ℝ, v ∈ Icc (-δ) δ ∧ g v x = z := by
  have hiff {δ : ℝ} (hδ : 0 ≤ δ) (x z : X) (v : ℝ) : (g.localStrongStableSet (g v x) δ ∩
      g.localStrongUnstableSet z δ).Nonempty ↔ g v x = z := by
    rw [Flow.localStrongStableSet_eq_singleton_of_isometry hg hδ,
      Flow.localStrongUnstableSet_eq_singleton_of_isometry hg hδ, singleton_inter_nonempty,
      mem_singleton_iff]
  constructor
  · refine fun h ↦ ⟨h.no_fixed_point, ?_⟩
    obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
    refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
    simpa only [hiff hδ.1.le] using hglue δ hδ
  · rintro ⟨hfix, δ₀, hδ₀, hglue⟩
    refine ⟨hfix, ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩,
      1, one_pos, 1, one_pos, 1, le_rfl, fun x y hy t _ ↦ ?_, fun x y hy t _ ↦ ?_⟩
    · simpa only [hiff hδ.1.le] using hglue δ hδ
    · rw [Flow.localStrongStableSet_eq_singleton_of_isometry hg zero_le_one,
        mem_singleton_iff] at hy
      simp [hy]
    · rw [Flow.localStrongUnstableSet_eq_singleton_of_isometry hg zero_le_one,
        mem_singleton_iff] at hy
      simp [hy]

end TauCeti

namespace AddCircle

open TauCeti

/-- The flow on the circle `AddCircle p` translating at unit speed has hyperbolic local product
structure. -/
theorem hasFlowHyperbolicLocalProductStructure_translationFlow {p : ℝ} (hp : 0 < p) :
    HasFlowHyperbolicLocalProductStructure (translationFlow p) := by
  refine (hasFlowHyperbolicLocalProductStructure_iff_of_isometry fun t ↦ ?_).2
    ⟨fun x ↦ ⟨p / 2, fun h ↦ ?_⟩, p / 4, by positivity, fun δ ⟨hδ, hδp⟩ ↦ ⟨δ, hδ, fun x z hxz ↦ ?_⟩⟩
  · rw [translationFlow_eq_add_right]
    exact isometry_add_right _
  · rw [translationFlow_apply, add_eq_left, ← coe_zero] at h
    linarith [eq_of_coe_eq_of_abs_sub_lt h (by
      rw [sub_zero, abs_of_pos (by positivity)]
      exact half_lt_self hp)]
  · obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (z - x)
    have hv : x + ((y - round (p⁻¹ * y) * p : ℝ) : AddCircle p) = z := by simp [hy, coe_period]
    have habs : |y - round (p⁻¹ * y) * p| < δ := by
      rwa [← norm_eq, hy, ← dist_eq_norm, dist_comm]
    refine ⟨y - round (p⁻¹ * y) * p, ⟨abs_le.1 habs.le, by rw [translationFlow_apply, hv]⟩,
      fun v ⟨hvδ, hvz⟩ ↦ ?_⟩
    rw [translationFlow_apply, ← hv, add_right_inj] at hvz
    refine eq_of_coe_eq_of_abs_sub_lt hvz ((abs_sub v _).trans_lt ?_)
    linarith [abs_le.2 hvδ]

/-- A linear flow `(a, b) ↦ (a + t, b + α t)` on a two-dimensional torus, of any slope `α`, does
not have hyperbolic local product structure: the points near `x` and off its orbit segment are not
of the form `g v x` for a small `v`. -/
theorem not_hasFlowHyperbolicLocalProductStructure_prod {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (α : ℝ) {g : Flow ℝ (AddCircle p × AddCircle q)}
    (hg : ∀ t x, g t x = (x.1 + t, x.2 + (α * t : ℝ))) :
    ¬ HasFlowHyperbolicLocalProductStructure g := by
  intro h
  obtain ⟨-, δ₀, hδ₀, hglue⟩ :=
    (hasFlowHyperbolicLocalProductStructure_iff_of_isometry fun t ↦ by
      rw [funext (hg t)]
      exact (isometry_add_right _).prodMap (isometry_add_right _)).1 h
  obtain ⟨e, he, hprod⟩ := hglue (min δ₀ (p / 2)) ⟨lt_min hδ₀ (by positivity), min_le_left _ _⟩
  -- the point at height `s` over `0`, for `s` small
  set s := min (e / 2) (q / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  obtain ⟨v, ⟨hv, hvs⟩, -⟩ := hprod (x := (0, 0)) (z := (0, (s : AddCircle q))) (by
    rw [Prod.dist_eq, dist_self, max_lt_iff, dist_comm, dist_zero_right]
    refine ⟨he, (QuotientAddGroup.norm_mk_le_norm (m := s)).trans_lt ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self he))
  rw [hg, Prod.mk.injEq, zero_add, zero_add] at hvs
  obtain ⟨hv₀, hvs⟩ := hvs
  have hv₀ : v = 0 := eq_of_coe_eq_of_abs_sub_lt (by rw [hv₀, coe_zero]) (by
    rw [sub_zero]
    linarith [abs_le.2 hv, min_le_right δ₀ (p / 2)])
  rw [hv₀, mul_zero] at hvs
  refine hs.ne (eq_of_coe_eq_of_abs_sub_lt hvs ?_)
  rw [zero_sub, abs_neg, abs_of_pos hs]
  exact (min_le_right _ _).trans_lt (half_lt_self hq)

end AddCircle
