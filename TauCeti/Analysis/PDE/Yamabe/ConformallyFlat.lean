/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Restriction.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Conformally flat metrics on open subsets of Euclidean space

Let `U` be an open subset of a real inner product space `E` of dimension `n`, and let `u` be a
smooth positive function on `U`. This file defines the conformally flat metric
`u ^ (4 / (n - 2)) ⟪·, ·⟫` on `U` (`TauCeti.Yamabe.conformallyFlatMetric`) and computes its scalar
curvature. By the transformation law of the scalar curvature under conformal changes it is

`-aₙ u ^ (-(n + 2) / (n - 2)) Δu`, where `aₙ = 4 (n - 1) / (n - 2)`

(`TauCeti.Yamabe.scalarCurvature_conformallyFlatMetric`). In dimension `n ≥ 3` the metric is
therefore scalar-flat if and only if `u` is harmonic
(`TauCeti.Yamabe.scalarCurvature_conformallyFlatMetric_eq_zero_iff`). In general relativity this
says that the time-symmetric initial data set with metric `u ^ (4 / (n - 2)) ⟪·, ·⟫` and vanishing
second fundamental form solves the vacuum constraint equations exactly when `u` is harmonic: for
such data the constraints reduce to the vanishing of the scalar curvature.

## References

* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), equation (1.1)
  and §2.
* D. R. Brill, R. W. Lindquist, *Interaction energy in geometrostatics*, Phys. Rev. 131 (1963),
  471–476.
-/

public section

noncomputable section

open Bundle InnerProductSpace Laplacian Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Opens E} {u : E → ℝ}

/-- A real power of a function that is smooth and positive on an open set is smooth on the
corresponding open submanifold. -/
private theorem contMDiff_rpow_subtypeVal (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ x ∈ U, 0 < u x)
    (p : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x : U ↦ u x ^ p := fun x ↦
  contMDiffAt_subtype_iff.2 ((hu.contDiffAt (U.isOpen.mem_nhds x.property)).rpow_const_of_ne
    (hpos x x.property).ne').contMDiffAt

/-- The conformally flat metric `u ^ (4 / (n - 2)) ⟪·, ·⟫` on an open subset `U` of a real inner
product space of dimension `n`, for a function `u` which is smooth and positive on `U`. -/
def conformallyFlatMetric (U : Opens E) (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x ∈ U, 0 < u x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x) :=
  (((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top).restrictOpenTangentSpace U).rescale
    (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2)))
    (contMDiff_rpow_subtypeVal hu hpos _) fun x ↦ Real.rpow_pos_of_pos (hpos x x.property) _

/-- The conformally flat metric with factor `u` is `u ^ (4 / (n - 2))` times the inner product of
the ambient space, transported to `U` by the inclusion. -/
theorem conformallyFlatMetric_inner (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ x ∈ U, 0 < u x) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (conformallyFlatMetric U u hu hpos).inner x v w =
      u x ^ (4 / ((finrank ℝ E : ℝ) - 2)) *
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x w) := by
  rw [conformallyFlatMetric, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner_mfderiv_subtype_val,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    Manifold.inner_tangentSpace_vectorSpace]

variable [FiniteDimensional ℝ E]

/-- **Scalar curvature of a conformally flat metric.** In dimension `n ≠ 2` the scalar curvature
of `u ^ (4 / (n - 2)) ⟪·, ·⟫` is `u ^ (-(n + 2) / (n - 2)) (-aₙ Δu)`, where
`aₙ = 4 (n - 1) / (n - 2)`. -/
theorem scalarCurvature_conformallyFlatMetric (hn : finrank ℝ E ≠ 2) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x ∈ U, 0 < u x) (x : U) :
    (conformallyFlatMetric U u hu hpos).scalarCurvature x =
      u x ^ (-((finrank ℝ E : ℝ) + 2) / ((finrank ℝ E : ℝ) - 2)) *
        (conformalCoefficient (finrank ℝ E) * -Δ u x) := by
  have hx : ContDiffAt ℝ 2 u x := (hu.contDiffAt (U.isOpen.mem_nhds x.property)).of_le (by simp)
  let g := (riemannianMetricVectorSpace E).ofLE (m := ∞) le_top
  rw [conformallyFlatMetric, scalarCurvature_rescale_eq_rpow_mul_conformalLaplacian _ hn
    (u := fun x : U ↦ u x) (fun x ↦ hpos x x.property), conformalLaplacian_def,
    ← (g.restrictOpenTangentSpace U).scalarCurvature_def x,
    g.scalarCurvature_restrictOpenTangentSpace U x,
    ContMDiffRiemannianMetric.scalarCurvature_riemannianMetricVectorSpace_ofLE, zero_mul, add_zero,
    Manifold.laplaceBeltrami_restrictOpenTangentSpace_eq_laplacian U hx]

/-- **Scalar-flat conformally flat metrics.** In dimension `n ≥ 3` the metric
`u ^ (4 / (n - 2)) ⟪·, ·⟫` on an open subset `U` of Euclidean space has vanishing scalar curvature
if and only if `u` is harmonic on `U`. Equivalently, the time-symmetric initial data set given by
this metric is vacuum if and only if `u` is harmonic. -/
theorem scalarCurvature_conformallyFlatMetric_eq_zero_iff (hn : 3 ≤ finrank ℝ E)
    (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ x ∈ U, 0 < u x) :
    (conformallyFlatMetric U u hu hpos).scalarCurvature = 0 ↔ HarmonicOnNhd u U := by
  have ha : conformalCoefficient (finrank ℝ E) ≠ 0 := (conformalCoefficient_pos (by omega)).ne'
  have key (x : U) : (conformallyFlatMetric U u hu hpos).scalarCurvature x = 0 ↔ Δ u x = 0 := by
    rw [scalarCurvature_conformallyFlatMetric (by omega)]
    simp [ha, (Real.rpow_pos_of_pos (hpos x x.property) _).ne']
  refine ⟨fun h x hx ↦ ⟨(hu.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp), ?_⟩,
    fun h ↦ funext fun x ↦ (key x).2 (h x x.property).2.self_of_nhds⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy using (key ⟨y, hy⟩).1 (congrFun h _)

end TauCeti.Yamabe
