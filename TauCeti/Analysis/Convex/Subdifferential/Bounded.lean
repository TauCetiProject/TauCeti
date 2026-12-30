/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Convex.DirectionalDerivative
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Boundedness of the subdifferential at a point

Let `E` be a real Banach space and `f : E → EReal`. If `f` does not take the value `⊤` near `x`,
then the continuous linear subgradients of `f` at `x` form a norm-bounded subset of the dual. No
convexity or continuity of `f` is assumed.

## Main results

* `TauCeti.isBounded_subdifferential`: the subdifferential at an interior point of the effective
  domain is bounded.
-/

public section

namespace TauCeti

open Filter Set Topology

/-- On a real Banach space, the continuous linear subgradients of `f : E → EReal` at `x` form a
bounded set, provided `f` does not take the value `⊤` near `x`. No convexity is needed. -/
theorem isBounded_subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → EReal} {x : E} (hx : ∀ᶠ y in 𝓝 x, f y ≠ ⊤) :
    Bornology.IsBounded (subdifferential (topDualPairing ℝ E).flip f x) := by
  -- Every directional derivative at `x` is below `⊤`, and it bounds the subgradients.
  have hbound (d : E) : ∃ c : ℝ, ∀ u ∈ subdifferential (topDualPairing ℝ E).flip f x, u d ≤ c := by
    obtain ⟨t, htop, ht⟩ :=
      ((tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x d).eventually hx).and
        self_mem_nhdsWithin |>.exists
    refine ⟨t⁻¹ * ((f (x + t • d)).toReal - (f x).toReal), fun u hu ↦ ?_⟩
    have h := ((mem_subdifferential_iff_forall_le_dirDeriv _).1 hu d).trans (dirDeriv_le ht)
    rw [← EReal.coe_toReal htop (apply_ne_bot_of_mem_subdifferential _ hu _),
      ← EReal.coe_toReal (ne_top_of_mem_subdifferential _ hu) (ne_bot_of_mem_subdifferential _ hu),
      ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, LinearMap.flip_apply,
      topDualPairing_apply] at h
    exact h
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun u : subdifferential (topDualPairing ℝ E).flip f x ↦ (u : StrongDual ℝ E))
    fun d ↦ by
      obtain ⟨c, hc⟩ := hbound d
      obtain ⟨c', hc'⟩ := hbound (-d)
      refine ⟨max c c', fun u ↦ ?_⟩
      have h' := hc' u u.property
      rw [map_neg] at h'
      rw [Real.norm_eq_abs]
      exact abs_le'.2 ⟨(hc u u.property).trans (le_max_left _ _), h'.trans (le_max_right _ _)⟩
  exact isBounded_iff_forall_norm_le.2 ⟨C, fun u hu ↦ hC ⟨u, hu⟩⟩

end TauCeti
