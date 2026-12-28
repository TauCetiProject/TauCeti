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
import TauCeti.Dynamics.Flow.LocalProduct.Isometry

/-!
# Checks: hyperbolic local product structure of isometric flows

Two flows by isometries, checked with
`TauCeti.hasFlowHyperbolicLocalProductStructure_iff_of_isometry`:

* the translation flow of a circle, which is the flow on one periodic orbit, has hyperbolic local
  product structure (`hasFlowHyperbolicLocalProductStructure_translationFlow`);
* the linear flow `(a, b) ↦ (a + t, b + α t)` on a two-dimensional torus, of any slope `α`, does
  not have it (`not_hasFlowHyperbolicLocalProductStructure_prod`).
-/

public section

open Set

namespace TauCeti.Examples.FlowLocalProduct

open AddCircle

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

end TauCeti.Examples.FlowLocalProduct
