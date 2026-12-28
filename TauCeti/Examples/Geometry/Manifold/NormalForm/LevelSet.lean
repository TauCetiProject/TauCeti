/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.NormalForm.LevelSet

/-!
# Checks of the local regular value theorem on Banach manifolds

* **Spheres.** On a real Hilbert space `V`, the sphere through `x ≠ 0` centred at `0` is a level
  set of `y ↦ ‖y‖²`. The derivative of this function at `x` is `v ↦ 2 ⟪x, v⟫`, so the local regular
  value theorem flattens the sphere near `x` onto the orthogonal complement of the line through
  `x`, by an analytic chart. The unit sphere is the case `‖x‖ = 1`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (3.2) and Theorem 3.5.
-/

public section

open Metric Set
open scoped Manifold InnerProductSpace

namespace TauCeti.Examples.LevelSet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {x : V}

/-- In a real Hilbert space, an analytic chart centred at `x ≠ 0` flattens the sphere through `x`
centred at `0` onto the orthogonal complement of the line through `x`. -/
theorem exists_isSliceChart_sphere_norm (hx : x ≠ 0) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ⊤, x ∈ φ.source ∧ φ x = 0 ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((ℝ ∙ x)ᗮ : Set V) (sphere 0 ‖x‖) := by
  obtain ⟨φ, hxφ, -, hφ0, -, hφ⟩ :=
    ((contDiff_norm_sq ℝ (E := V) (n := ⊤)).contMDiff.contMDiffOn).exists_isSliceChart_preimage
      isOpen_univ (mem_univ x) le_top (by
        rw [mfderiv_eq_fderiv]
        exact hasRightInverse_fderiv_norm_sq (E := V) hx)
  refine ⟨φ, hxφ, hφ0, ?_⟩
  rw [mfderiv_eq_fderiv, preimage_norm_sq_singleton] at hφ
  -- `mfderiv_eq_fderiv` only inserts the identification of the tangent spaces with `V` and `ℝ`.
  exact ker_fderiv_norm_sq x ▸ hφ

/-- In a real Hilbert space, an analytic chart centred at a point `x` of the unit sphere flattens
the unit sphere onto the orthogonal complement of the line through `x`. -/
theorem exists_isSliceChart_unitSphere (hx : x ∈ sphere (0 : V) 1) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ⊤, x ∈ φ.source ∧ φ x = 0 ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((ℝ ∙ x)ᗮ : Set V) (sphere 0 1) := by
  have h := exists_isSliceChart_sphere_norm (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  rwa [mem_sphere_zero_iff_norm.1 hx] at h

end TauCeti.Examples.LevelSet
