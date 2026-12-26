/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Orbits near an attracting fixed point

Let `g` be a one-variable map over a nontrivially normed field `𝕜`, differentiable at a fixed
point `0` with multiplier `λ = g'(0)`. If `‖λ‖ < c ≤ 1`, then every neighbourhood of `0` contains
a ball that `g` maps into itself and on which the orbits shrink geometrically:
`‖g^[n] z‖ ≤ c ^ n * ‖z‖`. This is the basic estimate of the local theory at an attracting fixed
point; it is used for the Koenigs linearization in
`TauCeti.Dynamics.Holomorphic.Local.Koenigs`.

## Main results

* `TauCeti.exists_ball_mapsTo_norm_iterate_le`: the forward-invariant ball with geometric
  contraction of orbits.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {g : 𝕜 → 𝕜}

/-- **Orbits near an attracting fixed point shrink geometrically.** If `g 0 = 0`, `g` is
differentiable at `0` and `‖g'(0)‖ < c ≤ 1`, every neighbourhood of `0` contains a ball that `g`
maps into itself and on which `‖g^[n] z‖ ≤ c ^ n * ‖z‖` for all `n`. -/
theorem exists_ball_mapsTo_norm_iterate_le (hg0 : g 0 = 0) (hg : DifferentiableAt 𝕜 g 0)
    {c : ℝ} (hc : ‖deriv g 0‖ < c) (hc1 : c ≤ 1) {s : Set 𝕜} (hs : s ∈ 𝓝 0) :
    ∃ r > 0, ball (0 : 𝕜) r ⊆ s ∧ MapsTo g (ball (0 : 𝕜) r) (ball (0 : 𝕜) r) ∧
      ∀ z ∈ ball (0 : 𝕜) r, ∀ n : ℕ, ‖g^[n] z‖ ≤ c ^ n * ‖z‖ := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc.le
  -- the difference quotient `dslope g 0` is continuous at `0`, with value `g'(0)` there
  have hev : ∀ᶠ z in 𝓝 (0 : 𝕜), z ∈ s ∧ ‖dslope g 0 z‖ < c :=
    (eventually_mem_set.2 hs).and <| (continuousAt_dslope_same.2 hg).norm.eventually
      (gt_mem_nhds (by simpa [dslope_same] using hc))
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 hev
  -- `g z = z * dslope g 0 z`, so `‖g z‖ ≤ c * ‖z‖` on the ball
  have hlin : ∀ z ∈ ball (0 : 𝕜) r, ‖g z‖ ≤ c * ‖z‖ := fun z hz => by
    rw [← sub_smul_dslope_of_zero hg0 z, sub_zero, smul_eq_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hball z hz).2.le (norm_nonneg z)
  have hmaps : MapsTo g (ball (0 : 𝕜) r) (ball (0 : 𝕜) r) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖g z‖ ≤ c * ‖z‖ := hlin z (mem_ball_zero_iff.2 hz)
      _ ≤ 1 * ‖z‖ := by gcongr
      _ < r := by rwa [one_mul]
  refine ⟨r, hr, fun z hz => (hball z hz).1, hmaps, fun z hz n => ?_⟩
  simpa only [Function.iterate_zero, id_eq] using
    le_geom (u := fun n => ‖g^[n] z‖) hc0 n fun k _ => by
      simpa only [Function.iterate_succ_apply'] using hlin _ (hmaps.iterate k hz)

end TauCeti
