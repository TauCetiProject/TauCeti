/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# Collapsing the critical points of a Morse function by a homotopy

A Morse function on a compact manifold has finitely many critical points, and a finite set of points
of a manifold has the homotopy extension property. So a map `φ : W → Y` on an open subset `W` is
homotopic to a map sending every critical point in `W` to a given point `y₀`, as soon as the images
of these critical points can be joined to `y₀`
(`TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`). In DG Morse theory, such a map
evaluates the trajectories between critical points as loops at `y₀`.

## Main results

* `TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`: a map on an open subset is
  homotopic to one collapsing the critical points.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Evaluation maps collapsing the critical points exist.** Let `f` be a Morse function on a
compact manifold, `W` an open subset, and `φ : W → Y` a map sending each critical point of `f` in
`W` to a point which can be joined to `y₀`. Then `φ` is homotopic to a map sending every critical
point of `f` in `W` to `y₀`. -/
theorem IsMorse.exists_homotopic_forall_criticalPointsIn_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : IsMorse 𝓘(ℝ, E) f) {W : Set M} (hW : IsOpen W) {Y : Type*} [TopologicalSpace Y]
    (φ : C(W, Y)) {y₀ : Y}
    (h : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, Joined (φ ⟨x, x.property⟩) y₀) :
    ∃ θ : C(W, Y), φ.Homotopic θ ∧
      ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀ := by
  -- An open subset is charted on the model space of the manifold.
  let : ChartedSpace E W := inferInstanceAs (ChartedSpace E (⟨W, hW⟩ : TopologicalSpace.Opens M))
  obtain ⟨θ, hθ, hθy⟩ := (hf.finite_criticalPoints.preimage
    (Subtype.val_injective (p := (· ∈ W))).injOn).exists_homotopic_forall_eq E φ (y := fun _ ↦ y₀)
      fun x hx ↦ h ⟨⟨x, hx⟩, x.property⟩
  exact ⟨θ, hθ, fun x ↦ hθy _ x.val.property⟩

end TauCeti
