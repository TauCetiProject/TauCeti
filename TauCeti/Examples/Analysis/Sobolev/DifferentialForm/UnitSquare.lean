/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.TangentialTrace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Tangential trace on the unit square

The one-form `dy` is entirely tangential on the open left edge of the unit square
and entirely normal on the open bottom edge. Both computations are pointwise since
the boundary locally agrees with a line.
-/

public section

open Filter Set Module
open scoped Topology RealInnerProductSpace

namespace TauCeti.Examples

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "e₂" => (WithLp.toLp 2 (0, 1) : E)

private theorem tangentialTrace_openUnitSquare_of_eventuallyEq {x ν : E} (hν : ν ≠ 0)
    (h : frontier openUnitSquare =ᶠ[𝓝 x] ((ℝ ∙ ν)ᗮ : Set E)) (hx : ⟪x, ν⟫ = 0) :
    (frontier openUnitSquare).tangentialTrace 1 (fun _ ↦ Covector.ofVector E e₂) x =
      Covector.ofVector E ((ℝ ∙ ν)ᗮ.starProjection e₂) := by
  have hd : finrank ℝ (ℝ ∙ ν)ᗮ = 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hp := (ℝ ∙ ν)ᗮ.ofCovector_tangentialTrace_eq
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx) (fun _ ↦ Covector.ofVector E e₂)
  rw [hd] at hp
  apply Covector.ext
  rw [tangentialTrace_congr_nhds 1 h, hp]
  ext v
  simp [Submodule.inner_starProjection_left_eq_right]

/-- On the left edge of the unit square the tangential trace of `dy` is `dy`. -/
theorem tangentialTrace_openUnitSquare_left {x : E} (hx : x.fst = 0) (hy : x.snd ∈ Ioo 0 1) :
    (frontier openUnitSquare).tangentialTrace 1 (fun _ ↦ Covector.ofVector E e₂) x =
      Covector.ofVector E e₂ := by
  let ν : E := WithLp.toLp 2 (1, 0)
  have h : frontier openUnitSquare =ᶠ[𝓝 x] ((ℝ ∙ ν)ᗮ : Set E) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [(WithLp.continuous_snd 2 ℝ ℝ).continuousAt (isOpen_Ioo.mem_nhds hy),
      (WithLp.continuous_fst 2 ℝ ℝ).continuousAt.eventually (gt_mem_nhds (hx.trans_lt zero_lt_one))]
      with w hw h
    suffices w ∈ frontier openUnitSquare ↔ w.fst = 0 by
      simpa [Submodule.mem_orthogonal_singleton_iff_inner_left, WithLp.prod_inner_apply, ν]
    exact ⟨fun hmem ↦ fst_eq_zero_of_mem_frontier_openUnitSquare hmem h hw,
      fun he ↦ mem_frontier_openUnitSquare_of_fst_eq_zero he (Ioo_subset_Icc_self hw)⟩
  have hν : ν ≠ 0 := by simp [ν]
  rw [tangentialTrace_openUnitSquare_of_eventuallyEq hν h
      (by simp [ν, WithLp.prod_inner_apply, hx]),
    Submodule.starProjection_eq_self_iff.mpr]
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, ν, WithLp.prod_inner_apply]

/-- On the bottom edge of the unit square the tangential trace of `dy` vanishes. -/
theorem tangentialTrace_openUnitSquare_bottom {x : E} (hx : x.fst ∈ Ioo 0 1) (hy : x.snd = 0) :
    (frontier openUnitSquare).tangentialTrace 1 (fun _ ↦ Covector.ofVector E e₂) x = 0 := by
  have h : frontier openUnitSquare =ᶠ[𝓝 x] ((ℝ ∙ e₂)ᗮ : Set E) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [(WithLp.continuous_fst 2 ℝ ℝ).continuousAt (isOpen_Ioo.mem_nhds hx),
      (WithLp.continuous_snd 2 ℝ ℝ).continuousAt.eventually (gt_mem_nhds (hy.trans_lt zero_lt_one))]
      with w hw h
    simp [mem_frontier_openUnitSquare, Submodule.mem_orthogonal_singleton_iff_inner_left,
      WithLp.prod_inner_apply]
    simp at hw h
    grind
  have hν : e₂ ≠ 0 := by simp
  rw [tangentialTrace_openUnitSquare_of_eventuallyEq hν h (by simp [WithLp.prod_inner_apply, hy]),
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero, map_zero]

end TauCeti.Examples
