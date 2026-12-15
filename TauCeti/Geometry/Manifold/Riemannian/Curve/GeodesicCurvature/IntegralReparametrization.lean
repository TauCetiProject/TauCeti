/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Reparametrization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reparametrizing the signed geodesic-curvature integral

The signed curvature multiplied by speed transforms by the derivative of the parameter
change. Consequently the integral follows the order of the new endpoints.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ η : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ}

/-- A decreasing reparametrization gives the signed geodesic-curvature integral between
the transformed endpoints. Agreement in the interior of the interval suffices. -/
theorem integral_geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_eq_of_deriv_nonpos
    (o : Orientation I M (Fin 2))
    (heq : EqOn η (γ ∘ φ) (Ioo (min a b) (max a b))) (hφc : ContinuousOn φ (uIcc a b))
    (hφ : ∀ t ∈ Ioo (min a b) (max a b), ContDiffAt ℝ 2 φ t)
    (hγ : ∀ t ∈ Ioo (min a b) (max a b), ContMDiffAt 𝓘(ℝ) I 2 γ (φ t))
    (hφ' : ∀ t ∈ Ioo (min a b) (max a b), deriv φ t ≤ 0) :
    (∫ t in a..b, geodesicCurvature η (orientedUnitNormal o η) t * ‖curveVelocity I η t‖) =
      ∫ t in φ a..φ b,
        geodesicCurvature γ (orientedUnitNormal o γ) t * ‖curveVelocity I γ t‖ := by
  let k (t : ℝ) := geodesicCurvature γ (orientedUnitNormal o γ) t * ‖curveVelocity I γ t‖
  calc
    _ = ∫ t in a..b, (k ∘ φ) t * deriv φ t := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      have he : η =ᶠ[𝓝 t] γ ∘ φ :=
        mem_of_superset (isOpen_Ioo.mem_nhds ht) heq
      exact (he.geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_eq o).trans
        (geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_comp o (hγ t ht) (hφ t ht))
    _ = _ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hφc
      (fun t ht ↦ ((hφ t ht).differentiableAt two_ne_zero).hasDerivAt) hφ'

/-- A pair of sides with a decreasing parameter change and reversed endpoints has zero
total signed geodesic-curvature contribution. -/
theorem integral_geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_add_eq_zero_of_comp
    (o : Orientation I M (Fin 2)) {c d : ℝ}
    (heq : EqOn η (γ ∘ φ) (Ioo (min a b) (max a b))) (hφc : ContinuousOn φ (uIcc a b))
    (hφ : ∀ t ∈ Ioo (min a b) (max a b), ContDiffAt ℝ 2 φ t)
    (hγ : ∀ t ∈ Ioo (min a b) (max a b), ContMDiffAt 𝓘(ℝ) I 2 γ (φ t))
    (hφ' : ∀ t ∈ Ioo (min a b) (max a b), deriv φ t ≤ 0) (ha : φ a = d) (hb : φ b = c) :
    (∫ t in a..b, geodesicCurvature η (orientedUnitNormal o η) t * ‖curveVelocity I η t‖) +
      (∫ t in c..d, geodesicCurvature γ (orientedUnitNormal o γ) t * ‖curveVelocity I γ t‖) =
      0 := by
  rw [integral_geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_eq_of_deriv_nonpos
      o heq hφc hφ hγ hφ',
    ha, hb, intervalIntegral.integral_symm (a := d) (b := c), add_neg_cancel]

end TauCeti.Manifold
