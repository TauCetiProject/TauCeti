/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Geometry.Euclidean.PlaneProjection.Dimension
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# The graph of the Cantor function and its projections

The graph of the Cantor function `C` over `[0, 1]`, placed in the Euclidean plane, is a compact
set of Hausdorff dimension `1`: it is connected and not a point, so its dimension is at least `1`,
and it is the graph of a monotone function, so its dimension is at most `1`. Its projection onto
the second axis, in the direction `π / 2`, is `[0, 1]`.

Marstrand's projection theorem therefore says that almost every projection of the graph has
dimension `min 1 1 = 1`. Here every projection does: the projection in the direction `θ` is the
image of `[0, 1]` under the continuous map `t ↦ cos θ · t + sin θ · C t`, an interval, and that
map is not constant, since `C` is not the identity on `[0, 1]`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Corollary 3.5.2 (Marstrand's projection theorem).
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The graph `{(t, C t) : t ∈ [0, 1]}` of the Cantor function `C` over `[0, 1]`, as a subset of
the Euclidean plane. -/
noncomputable def cantorFunctionGraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclideanPlaneEquivProdL.symm '' (Icc 0 1).graphOn cantorFunction

/-- A point `p` of the plane lies on the graph of the Cantor function exactly when `p 0 ∈ [0, 1]`
and `p 1 = C (p 0)`. -/
@[simp]
theorem mem_cantorFunctionGraph {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cantorFunctionGraph ↔ p 0 ∈ Icc 0 1 ∧ p 1 = cantorFunction (p 0) := by
  rw [cantorFunctionGraph, ContinuousLinearEquiv.image_symm_eq_preimage, mem_preimage,
    euclideanPlaneEquivProdL_apply, mem_graphOn]
  exact and_congr_right fun _ ↦ eq_comm

/-- The graph of the Cantor function is the image of `[0, 1]` under `t ↦ (t, C t)`. -/
theorem cantorFunctionGraph_eq_image :
    cantorFunctionGraph = (fun t ↦ !₂[t, cantorFunction t]) '' Icc 0 1 := by
  rw [cantorFunctionGraph, graphOn, image_image]
  simp only [euclideanPlaneEquivProdL_symm_apply]

/-- The graph of the Cantor function is compact. -/
theorem isCompact_cantorFunctionGraph : IsCompact cantorFunctionGraph :=
  (isCompact_Icc.image (continuous_id.prodMk continuous_cantorFunction)).image
    euclideanPlaneEquivProdL.symm.continuous

/-- The graph of the Cantor function has Hausdorff dimension `1`. -/
theorem dimH_cantorFunctionGraph : dimH cantorFunctionGraph = 1 := by
  refine le_antisymm ?_ ?_
  · rw [cantorFunctionGraph, ContinuousLinearEquiv.dimH_image]
    exact (monotone_cantorFunction.monotoneOn _).locallyBoundedVariationOn.dimH_graphOn_le_one
  · rw [cantorFunctionGraph_eq_image]
    refine IsPreconnected.one_le_dimH (isPreconnected_Icc.image _ (Continuous.continuousOn
      (by fun_prop))) ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        _, mem_image_of_mem _ (right_mem_Icc.2 zero_le_one), fun h ↦ ?_⟩
    simpa using congr_arg (· 0) h

/-- The projection of the graph of the Cantor function in the direction `π / 2`, onto the second
axis, is `[0, 1]`. -/
theorem image_planeLineProj_pi_div_two_cantorFunctionGraph :
    planeLineProj (π / 2) '' cantorFunctionGraph = Icc 0 1 := by
  rw [cantorFunctionGraph_eq_image, image_image]
  simpa [planeLineProj_pi_div_two_apply] using image_cantorFunction_unitInterval

/-- Every projection of the graph of the Cantor function has Hausdorff dimension `1`: there are
no exceptional directions in Marstrand's projection theorem for this set. -/
theorem dimH_image_planeLineProj_cantorFunctionGraph (θ : ℝ) :
    dimH (planeLineProj θ '' cantorFunctionGraph) = 1 := by
  refine le_antisymm ((dimH_image_planeLineProj_le θ _).trans (min_le_right _ _)) ?_
  rw [cantorFunctionGraph_eq_image, image_image]
  simp only [planeLineProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set p : ℝ → ℝ := fun t ↦ Real.cos θ * t + Real.sin θ * cantorFunction t
  refine IsPreconnected.one_le_dimH (isPreconnected_Icc.image _ (Continuous.continuousOn ?_)) ?_
  · fun_prop
  -- `p 0 = 0`, and `p` does not vanish on all of `[0, 1]`
  by_contra! hsub
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, p t = 0 := fun t ht ↦
    hsub (mem_image_of_mem _ ht) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) |>.trans
      (by simp [p])
  have h1 := h0 1 (right_mem_Icc.2 zero_le_one)
  simp only [p, cantorFunction_one, mul_one] at h1
  -- if `sin θ ≠ 0`, then `C` is the identity on `[0, 1]`, hence absolutely continuous there
  have hsin : Real.sin θ = 0 := by
    by_contra hsin
    refine not_absolutelyContinuousOnInterval_cantorFunction
      ((LipschitzWith.id.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval.congr
        fun t ht ↦ ?_)
    rw [uIcc_of_le zero_le_one] at ht
    have ht' := h0 t ht
    simp only [p, show Real.cos θ = -Real.sin θ by linarith] at ht'
    have h' : Real.sin θ * (cantorFunction t - t) = 0 := by linarith
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hsin)).symm
  have hcos : Real.cos θ = 0 := by linarith
  simpa [hsin, hcos] using Real.sin_sq_add_cos_sq θ

/-- Marstrand's projection theorem for the graph of the Cantor function: almost every projection
has dimension `min (dimH cantorFunctionGraph) 1 = 1`. -/
example : ∀ᵐ θ, dimH (planeLineProj θ '' cantorFunctionGraph) = 1 := by
  filter_upwards [ae_dimH_image_planeLineProj_eq isCompact_cantorFunctionGraph.isSigmaCompact]
    with θ h
  rw [h, dimH_cantorFunctionGraph, min_self]

end TauCeti
