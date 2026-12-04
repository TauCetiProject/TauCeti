/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Green.Affine.Triangle
import Mathlib.Analysis.Convex.Topology

/-!
# Stokes' theorem on a triangle

Green's theorem gives Stokes' theorem for a continuously differentiable one-form on
a neighborhood of a positively oriented triangle in the complex plane. The area integral
uses the ordered basis `(1, I)`, and the boundary uses the three directed segments.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Complex Set MeasureTheory

namespace TauCeti.Green

/-- The integral of the exterior derivative of a one-form on a positively oriented
triangle equals the oriented sum of its three edge integrals. -/
theorem integral_extDeriv_triangle {a b c : ℂ} (hdet : 0 < triangleDet a b c)
    {U : Set ℂ} (hU : IsOpen U) (hTU : convexHull ℝ {a, b, c} ⊆ U)
    {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U) :
    curveIntegral (fun z ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
        (ω z)) (Path.segment a b) +
      curveIntegral (fun z ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
        (ω z)) (Path.segment b c) -
      curveIntegral (fun z ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
        (ω z)) (Path.segment a c) =
      ∫ z in convexHull ℝ {a, b, c}, extDeriv ω z ![1, I] := by
  let L := fun z ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (ω z)
  let P := fun z ↦ ω z (fun _ ↦ 1)
  let Q := fun z ↦ ω z (fun _ ↦ I)
  have hL : L = oneForm P Q := by
    funext z
    ext v : 1
    rw [oneForm_apply]
    have hv : v.re • (1 : ℂ) + v.im • I = v := by simp [Algebra.smul_def]
    calc
      L z v = L z (v.re • (1 : ℂ) + v.im • I) := congrArg (L z) hv.symm
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp only [L, P, Q, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, smul_eq_mul]
        ring
  have hP : ContDiffOn ℝ 1 P U :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ (1 : ℂ))).contDiff.comp_contDiffOn hω
  have hQ : ContDiffOn ℝ 1 Q U :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ I)).contDiff.comp_contDiffOn hω
  -- Fold the linear map associated to the one-form before using its coordinate expression.
  change curveIntegral L (Path.segment a b) + curveIntegral L (Path.segment b c) -
      curveIntegral L (Path.segment a c) = _
  rw [hL, (green_triangle_of_det_ne_zero hdet.ne' hU hTU hP hQ).2,
    abs_of_pos hdet, div_self hdet.ne', one_mul]
  have hcompact : IsCompact (convexHull ℝ {a, b, c}) :=
    (((Set.finite_singleton c).insert b).insert a).isCompact_convexHull ℝ
  refine setIntegral_congr_fun hcompact.isClosed.measurableSet fun z hz ↦ ?_
  have hzD : DifferentiableAt ℝ ω z :=
    (hω.contDiffAt (hU.mem_nhds (hTU hz))).differentiableAt one_ne_zero
  rw [extDeriv_apply_pair_of_differentiableAt hzD]
  simp only [curl, P, Q]

end TauCeti.Green
