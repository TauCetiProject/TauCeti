/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# Collapsing the critical points of a Morse function by a homotopy

A Morse function on a compact manifold has finitely many critical points, and a finite set of points
of a manifold has the homotopy extension property. So a map `φ : W → Y` on an open subset `W` is
homotopic to a map sending every critical point in `W` to a given point `y₀`, as soon as the images
of these critical points can be joined to `y₀`
(`TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`). In DG Morse theory, such a map
evaluates the trajectories between critical points as loops at `y₀`.

Every path component of a compact manifold contains a minimum of a continuous function `f`, which is
a critical point. So if a weak homotopy equivalence `θ : M → Y` sends every critical point of `f` to
`y₀`, then `Y` is path connected
(`ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_of_criticalPoints_eq`).

## Main results

* `TauCeti.IsMorse.exists_homotopic_forall_criticalPointsIn_eq`: a map on an open subset is
  homotopic to one collapsing the critical points.
* `ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_of_criticalPoints_eq`: the
  target of a weak homotopy equivalence collapsing the critical points is path connected.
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

omit [FiniteDimensional ℝ E] in
/-- **The target of a weak homotopy equivalence collapsing the critical points is path connected.**
Let `f` be a continuous function on a compact manifold `M`, and `θ : M → Y` a weak homotopy
equivalence sending every critical point of `f` to `y₀`. Then `Y` is path connected. -/
theorem _root_.ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_of_criticalPoints_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] {Y : Type*}
    [TopologicalSpace Y] {θ : C(M, Y)} (hθ : θ.IsWeakHomotopyEquivalence) {f : M → ℝ}
    (hf : Continuous f) {y₀ : Y} (h : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) :
    PathConnectedSpace Y := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  -- The map `θ` meets every path component of `Y`. Every path component of `M` contains a minimum
  -- of `f`, a critical point, which `θ` sends to `y₀`.
  have hy₀ (y : Y) : Joined y₀ y := by
    obtain ⟨m, hm⟩ := hθ.exists_joined y
    obtain ⟨x, hx, hmin⟩ := (IsClosed.pathComponent m).isCompact.exists_isMinOn
      ⟨m, mem_pathComponent_self m⟩ hf.continuousOn
    have hcrit := (hmin.isLocalMin ((IsOpen.pathComponent m).mem_nhds hx)).mem_criticalPoints
      (I := 𝓘(ℝ, E)) BoundarylessManifold.isInteriorPoint
    rw [← h ⟨x, hcrit⟩]
    exact ((mem_pathComponent_iff.1 hx).symm.map θ.continuous).trans hm
  exact ⟨⟨y₀⟩, fun y y' ↦ (hy₀ y).symm.trans (hy₀ y')⟩

end TauCeti
