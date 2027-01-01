/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Defs
public import TauCeti.Geometry.Manifold.Curve.Endpoint.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.EMetricSpace.Cauchy

/-!
# Endpoints of curves of finite length in complete spaces

Let `σ` be a nondecreasing real function on the parameter set `s` of a curve `γ` that controls the
distances along the curve: `edist (γ x) (γ y) ≤ edist (σ x) (σ y)`. An example is the arc length. In
a complete space, a curve that is inextendible at one end has infinite length towards that end: `σ`
is unbounded there. Completeness is needed: the identity curve of the open interval `(0, 1)` is
inextendible at both ends and has length `1`.

## Main results

* `TauCeti.IsFutureInextendible.not_bddAbove_image` and
  `TauCeti.IsPastInextendible.not_bddBelow_image`.
-/

public section

open Set

namespace TauCeti

variable {α X : Type*} [LinearOrder α] [Nonempty α] [PseudoEMetricSpace X]
  [CompleteSpace X] {γ : α → X} {σ : α → ℝ} {s : Set α}

/-- **Future inextendible curves in a complete space have infinite length.** If the nondecreasing
function `σ` on the parameter set of a future inextendible curve controls the distances along the
curve, then `σ` is not bounded above. -/
theorem IsFutureInextendible.not_bddAbove_image (hγ : IsFutureInextendible γ s)
    (hσ : MonotoneOn σ s) (h : ∀ x ∈ s, ∀ y ∈ s, edist (γ x) (γ y) ≤ edist (σ x) (σ y)) :
    ¬BddAbove (σ '' s) := fun hb ↦ by
  have := hγ.nonempty.to_subtype
  have hlim := tendsto_atTop_ciSup (f := fun x : s ↦ σ x)
    (fun x y hxy ↦ hσ x.property y.property hxy)
    (by rwa [← image_eq_range])
  obtain ⟨p, hp⟩ := cauchy_map_iff_exists_tendsto.1 <|
    hlim.cauchy_map.map_of_edist_le (g := fun x : s ↦ γ x) fun x y ↦ h x x.property y y.property
  exact isFutureInextendible_iff.1 hγ ⟨p, hasFutureEndpoint_iff.2 hp⟩

/-- **Past inextendible curves in a complete space have infinite length.** If the nondecreasing
function `σ` on the parameter set of a past inextendible curve controls the distances along the
curve, then `σ` is not bounded below. -/
theorem IsPastInextendible.not_bddBelow_image (hγ : IsPastInextendible γ s)
    (hσ : MonotoneOn σ s) (h : ∀ x ∈ s, ∀ y ∈ s, edist (γ x) (γ y) ≤ edist (σ x) (σ y)) :
    ¬BddBelow (σ '' s) := fun hb ↦ by
  have := hγ.nonempty.to_subtype
  have hlim := tendsto_atBot_ciInf (f := fun x : s ↦ σ x)
    (fun x y hxy ↦ hσ x.property y.property hxy)
    (by rwa [← image_eq_range])
  obtain ⟨p, hp⟩ := cauchy_map_iff_exists_tendsto.1 <|
    hlim.cauchy_map.map_of_edist_le (g := fun x : s ↦ γ x) fun x y ↦ h x x.property y y.property
  exact isPastInextendible_iff.1 hγ ⟨p, hasPastEndpoint_iff.2 hp⟩

end TauCeti
