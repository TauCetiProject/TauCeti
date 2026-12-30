/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph

/-!
# Diffeotopies and boundary components

Every stage of a diffeotopy of a finite-dimensional manifold `M` with boundary maps the boundary of
`M` into itself. The path `t ↦ Φ (t, x)` of a boundary point `x` therefore stays in the boundary, so
a diffeotopy moves no boundary point out of its connected component of the boundary
(`TauCeti.Diffeotopy.apply_mem_connectedComponentIn_boundary`).
-/

public section

open Set unitInterval
open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} (Φ : Diffeotopy J n M)

/-- Every stage of a diffeotopy maps boundary points to boundary points. -/
theorem apply_mem_boundary (t : I) {x : M} (hx : x ∈ J.boundary M) : Φ (t, x) ∈ J.boundary M := by
  rw [← (Φ.timeSlice t).toHomeomorph.image_boundary J J]
  exact ⟨x, hx, by rw [Diffeomorph.coe_toHomeomorph, Φ.timeSlice_apply]⟩

/-- A diffeotopy moves no boundary point out of its connected component of the boundary. -/
theorem apply_mem_connectedComponentIn_boundary (t : I) {x : M} (hx : x ∈ J.boundary M) :
    Φ (t, x) ∈ connectedComponentIn (J.boundary M) x := by
  have hc : Continuous fun s : I ↦ Φ (s, x) :=
    Φ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, Φ.apply_zero x⟩
    (range_subset_iff.2 fun s ↦ Φ.apply_mem_boundary s hx) (mem_range_self t)

end TauCeti.Diffeotopy
