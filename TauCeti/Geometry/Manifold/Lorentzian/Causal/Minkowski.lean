/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Minkowski

/-!
# Chronological and causal futures in Minkowski space

In Minkowski space `ℝ × E`, time oriented by `∂_t`, the chronological future of a point `p` is the
open solid cone `I⁺(p) = {q | ‖q.2 - p.2‖ < q.1 - p.1}` and its causal future is the closed solid
cone `J⁺(p) = {q | ‖q.2 - p.2‖ ≤ q.1 - p.1}`; the pasts are the reflected cones. Straight segments
reach every point of these cones. Conversely, along a causal curve the displacement in space is at
most the displacement in time, and along a timelike curve it is strictly smaller
(`TauCeti.Manifold.norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation` and
`TauCeti.Manifold.norm_snd_sub_lt_of_isFutureTimelikeLipschitzCurve_minkowskiTimeOrientation`).

## Main results

* `TauCeti.Manifold.chronologicalFuture_minkowskiTimeOrientation` and
  `TauCeti.Manifold.causalFuture_minkowskiTimeOrientation`: `I⁺(p)` and `J⁺(p)`.
* `TauCeti.Manifold.chronologicalPast_minkowskiTimeOrientation` and
  `TauCeti.Manifold.causalPast_minkowskiTimeOrientation`: `I⁻(p)` and `J⁻(p)`.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-- **The chronological future in Minkowski space** is the open solid cone
`{q | ‖q.2 - p.2‖ < q.1 - p.1}`. -/
theorem chronologicalFuture_minkowskiTimeOrientation (p : ℝ × E) :
    (minkowskiTimeOrientation E k).chronologicalFuture p = {q | ‖q.2 - p.2‖ < q.1 - p.1} := by
  ext q
  rw [mem_chronologicalFuture_iff]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨γ, a, b, rfl, rfl, h⟩
    exact norm_snd_sub_lt_of_isFutureTimelikeLipschitzCurve_minkowskiTimeOrientation
      h.isFutureTimelikeLipschitzCurve
  · have h := (isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff (k := k) zero_lt_one p
      (q - p)).2 (by simpa using hq)
    simpa [mem_chronologicalFuture_iff] using h.mem_chronologicalFuture

/-- **The causal future in Minkowski space** is the closed solid cone
`{q | ‖q.2 - p.2‖ ≤ q.1 - p.1}`. -/
theorem causalFuture_minkowskiTimeOrientation (p : ℝ × E) :
    (minkowskiTimeOrientation E k).causalFuture p = {q | ‖q.2 - p.2‖ ≤ q.1 - p.1} := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rcases mem_causalFuture_iff.1 hq with rfl | ⟨γ, a, b, rfl, rfl, h⟩
    · simp
    · exact norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation h
  · rcases eq_or_ne q p with rfl | hqp
    · exact mem_causalFuture_self
    have h := (isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff (k := k)
      zero_lt_one p (q - p)).2 ⟨by simpa using hq, sub_ne_zero.2 hqp⟩
    simpa using h.isFutureCausalCurve.mem_causalFuture

/-- **The chronological past in Minkowski space** is the open solid cone
`{q | ‖q.2 - p.2‖ < p.1 - q.1}`. -/
theorem chronologicalPast_minkowskiTimeOrientation (p : ℝ × E) :
    (minkowskiTimeOrientation E k).chronologicalPast p = {q | ‖q.2 - p.2‖ < p.1 - q.1} := by
  ext q
  simp [chronologicalFuture_minkowskiTimeOrientation, norm_sub_rev]

/-- **The causal past in Minkowski space** is the closed solid cone
`{q | ‖q.2 - p.2‖ ≤ p.1 - q.1}`. -/
theorem causalPast_minkowskiTimeOrientation (p : ℝ × E) :
    (minkowskiTimeOrientation E k).causalPast p = {q | ‖q.2 - p.2‖ ≤ p.1 - q.1} := by
  ext q
  simp [causalFuture_minkowskiTimeOrientation, norm_sub_rev]

end TauCeti.Manifold
