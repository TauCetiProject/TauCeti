/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The plane of a simplex parametrized by its directions

The plane of the standard simplex on a finite set `σ` consists of the vectors of `σ → ℝ` with
coordinate sum one. After the choice of a point `w₀` of it, it is parametrized by `v ↦ w₀ + v`, for
`v` in the space of directions, the vectors with coordinate sum zero
(`TauCeti.singleParityCheckCode ℝ σ`). A map of the closed simplex into a manifold of dimension
`|σ| - 1` can be read in this parametrization as a map between spaces of the same dimension. This
file describes the directions that lead into the closed and the open simplex. The parametrization is
smooth by `Submodule.contMDiff_const_add`, and `HasMFDerivWithinAt.comp_const_add_subtypeL` gives
the derivative of a map read in it.

## Main results

* `TauCeti.add_singleParityCheckCode_mem_range_weights_iff`: `w₀ + v` lies in the closed simplex
  exactly when its coordinates are nonnegative.
* `TauCeti.isOpen_setOf_add_singleParityCheckCode_pos`: the directions into the open simplex form an
  open set.
* `TauCeti.uniqueDiffOn_setOf_add_singleParityCheckCode_nonneg`: the directions into the closed
  simplex, from a point of the open one, form a set with unique derivatives.
* `TauCeti.injective_comp_subtypeL_singleParityCheckCode`: the restriction to the directions of the
  derivative of a map is injective if the derivative vanishes at no nonzero direction.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {σ : Type*} [Fintype σ]

/-- A point of the plane of the simplex on `σ` lies in the closed simplex exactly when its
coordinates are nonnegative. -/
theorem add_singleParityCheckCode_mem_range_weights_iff {w₀ : σ → ℝ} (hw₀ : ∑ a, w₀ a = 1)
    {v : singleParityCheckCode ℝ σ} :
    w₀ + v ∈ range (fun t : Convexity.StdSimplex ℝ σ ↦ ⇑t.weights) ↔ ∀ a, 0 ≤ (w₀ + v) a := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine and_iff_left ?_
  simp only [Pi.add_apply, Finset.sum_add_distrib, hw₀]
  simpa using (mem_singleParityCheckCode ℝ σ).mp v.property

/-- The points of the plane through `w₀` parallel to the simplex on `σ` with positive
coordinates form an open set of directions. -/
theorem isOpen_setOf_add_singleParityCheckCode_pos (w₀ : σ → ℝ) :
    IsOpen {v : singleParityCheckCode ℝ σ | ∀ a, 0 < (w₀ + v) a} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const
    ((continuous_apply a).comp (continuous_const.add continuous_subtypeVal))

/-- The directions leading from a point `w₀` with positive coordinates to points with nonnegative
coordinates form a convex set with nonempty interior, so one with unique derivatives. -/
theorem uniqueDiffOn_setOf_add_singleParityCheckCode_nonneg {w₀ : σ → ℝ} (hw₀ : ∀ a, 0 < w₀ a) :
    UniqueDiffOn ℝ {v : singleParityCheckCode ℝ σ | ∀ a, 0 ≤ (w₀ + v) a} := by
  refine uniqueDiffOn_convex (fun v hv v' hv' a b ha hb hab i ↦ ?_) ⟨0, ?_⟩
  · have h₁ := mul_nonneg ha (hv i)
    have h₂ := mul_nonneg hb (hv' i)
    simp only [Pi.add_apply, Submodule.coe_add, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h₁ h₂ ⊢
    have h₃ : w₀ i = a * w₀ i + b * w₀ i := by rw [← add_mul, hab, one_mul]
    linarith
  · exact mem_interior.2 ⟨{v | ∀ a, 0 < (w₀ + v) a}, fun v hv a ↦ (hv a).le,
      isOpen_setOf_add_singleParityCheckCode_pos w₀, by simpa using hw₀⟩

/-- A linear map of coordinates which vanishes at no nonzero direction of the simplex on `σ`, as the
derivative of a simplex immersion, is injective on the directions. -/
theorem injective_comp_subtypeL_singleParityCheckCode {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {F' : (σ → ℝ) →L[ℝ] W}
    (hF' : ∀ u : σ → ℝ, ∑ a, u a = 0 → F' u = 0 → u = 0) :
    Function.Injective (F'.comp (singleParityCheckCode ℝ σ).subtypeL) :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦
    Subtype.ext (hF' u ((mem_singleParityCheckCode ℝ σ).mp u.property) hu)

end TauCeti
