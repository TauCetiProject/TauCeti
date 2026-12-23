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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x : V}

omit [InnerProductSpace ℝ V] in
/-- The level set of `y ↦ ‖y‖²` through `x` is the sphere of radius `‖x‖` centred at `0`. -/
theorem preimage_norm_sq_singleton (x : V) :
    (fun y : V ↦ ‖y‖ ^ 2) ⁻¹' {‖x‖ ^ 2} = sphere 0 ‖x‖ := by
  ext y
  rw [mem_preimage, mem_singleton_iff, mem_sphere_zero_iff_norm,
    pow_left_inj₀ (norm_nonneg y) (norm_nonneg x) two_ne_zero]

/-- The kernel of the derivative of `y ↦ ‖y‖²` at `x` is the orthogonal complement of the line
through `x`. -/
theorem ker_fderiv_norm_sq (x : V) :
    (fderiv ℝ (fun y : V ↦ ‖y‖ ^ 2) x).ker = (ℝ ∙ x)ᗮ := by
  ext v
  simp [fderiv_norm_sq_apply, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- At `x ≠ 0`, the derivative of `y ↦ ‖y‖²` has a continuous linear right inverse. -/
theorem hasRightInverse_fderiv_norm_sq (hx : x ≠ 0) :
    (fderiv ℝ (fun y : V ↦ ‖y‖ ^ 2) x).HasRightInverse := by
  refine .of_surjective_of_finiteDimensional fun c ↦ ⟨(c / (2 * ‖x‖ ^ 2)) • x, ?_⟩
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp only [fderiv_norm_sq_apply, map_smul, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

variable [CompleteSpace V]

/-- In a real Hilbert space, an analytic chart centred at `x ≠ 0` flattens the sphere through `x`
centred at `0` onto the orthogonal complement of the line through `x`. -/
theorem exists_isSliceChart_sphere_norm (hx : x ≠ 0) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ⊤, x ∈ φ.source ∧ φ x = 0 ∧
      IsSliceChart φ.toOpenPartialHomeomorph ((ℝ ∙ x)ᗮ : Set V) (sphere 0 ‖x‖) := by
  obtain ⟨φ, hxφ, -, hφ0, -, hφ⟩ :=
    ((contDiff_norm_sq ℝ (E := V) (n := ⊤)).contMDiff.contMDiffOn).exists_isSliceChart_preimage
      isOpen_univ (mem_univ x) le_top (by
        rw [mfderiv_eq_fderiv]
        exact hasRightInverse_fderiv_norm_sq (V := V) hx)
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
