/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Bordism
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Singular manifolds in a prescribed universe

A singular manifold over `X` consists of a closed manifold and a continuous map to `X`. The manifold
is modelled on a finite-dimensional real space, so it is small in every universe. Hence every
singular manifold is diffeomorphic over `X` to one in any given universe
(`SingularManifold.exists_diffeomorph_comp_eq`). The smallness of the type of classes of singular
manifolds is a separate statement, `ModelWithCorners.small_quotient_of_diffeomorph`.
-/

public section

open scoped Manifold ContDiff

universe u v

/-- **Representatives in any universe.** Every singular manifold `s` over `X` is diffeomorphic over
`X` to a singular manifold in any given universe: there are `t` and a `C^k` diffeomorphism
`φ : t.M → s.M` such that the map of `t` is that of `s` composed with `φ`. -/
theorem SingularManifold.exists_diffeomorph_comp_eq {X : Type*} [TopologicalSpace X] {k : ℕ∞ω}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (s : SingularManifold.{u} X k I) :
    ∃ (t : SingularManifold.{v} X k I) (φ : t.M ≃ₘ^k⟮I, I⟯ s.M), s.f ∘ φ = t.f := by
  have : Small.{v} s.M := ModelWithCorners.small_of_lindelof.{v} I s.M
  let e := (Shrink.homeomorph.{v} s.M).symm
  let := e.pullbackChartedSpace (H := H)
  have := e.pullback_isManifold I k
  have := e.symm.compactSpace
  have : BoundarylessManifold I (Shrink.{v} s.M) :=
    ⟨fun x ↦ (e.isInteriorPoint_iff I x).1 BoundarylessManifold.isInteriorPoint⟩
  exact ⟨⟨_, s.f ∘ e, s.hf.comp e.continuous⟩, e.pullbackDiffeomorph I k,
    congrArg (s.f ∘ ·) (e.coe_pullbackDiffeomorph I k)⟩
