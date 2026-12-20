/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.NormalizedMetric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Isometric normalized Morse charts

The normalized chart `ψ` of a Morse chart at a critical point `x` of `f`
(`TauCeti.MorseChart.normalizedChart`) is a partial diffeomorphism from `M` onto an open subset `U`
of `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim M`, in which

`f = f x - |v⁻|² + |v⁺|²`,

the first `λ` coordinates `v⁻` being those of negative weight, `λ` the Morse index. This file
reads its inverse as a map

`TauCeti.MorseChart.normalizedEuclideanChart φ : U → M`, `v ↦ ψ⁻¹ v`,

on the open set `U = TauCeti.MorseChart.normalizedChartDomain φ`. It is an open embedding onto the
source of the chart, sends `0` to `x`, and in it `f` is the quadratic model above.

When the metric of `M` is Euclidean in the normalized coordinates
(`TauCeti.MorseChart.IsNormalizedEuclidean`), as for the standard metrics of Morse–Smale theory
near the critical points, this map is a local Riemannian isometry from `U`, with the Euclidean
metric of `ℝⁿ`, to `M`, and conversely
(`TauCeti.MorseChart.isLocalRiemannianIsometry_normalizedEuclideanChart_iff`). In this chart `f` is
the diagonal quadratic model `f x + ∑ᵢ aᵢ vᵢ² / 2` with weights `aᵢ = ±2`, rather than the weights
`±1` of the Euclidean chart of a Morse chart (`TauCeti.MorseBottChart.euclideanChart`), in whose
coordinates the metric is twice the normalized one. These are the charts in which Witten's
localization compares the Witten Laplacian of such a metric with the harmonic oscillator of the
model, whose frequencies are then `±2`.

## Main definitions

* `TauCeti.MorseChart.normalizedChartDomain`: the open set of `ℝⁿ` covered by the normalized chart.
* `TauCeti.MorseChart.normalizedEuclideanChart`: the inverse of the normalized chart, read on that
  open set.

## Main results

* `TauCeti.MorseChart.isOpenEmbedding_normalizedEuclideanChart`: it is an open embedding onto the
  source.
* `TauCeti.MorseChart.eq_quadratic_normalizedEuclideanChart`: `f` is the normalized quadratic model
  in it.
* `TauCeti.MorseChart.isLocalRiemannianIsometry_normalizedEuclideanChart_iff`: it is a local
  Riemannian isometry exactly when the metric is Euclidean in the normalized coordinates.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. **18** (2012), [arXiv:1205.0713](https://arxiv.org/abs/1205.0713),
  Definition 1.1 (metrics Euclidean in Morse coordinates near the critical points).
-/

public section

noncomputable section

open Bundle Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

namespace MorseChart

variable (φ : MorseChart E f x)

/-- The **domain of the normalized Euclidean chart**: the open subset of `ℝⁿ` formed by the
normalized coordinates of the points of the chart, the target of the normalized chart. -/
def normalizedChartDomain : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨(φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm.source,
    (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm.open_source⟩

/-- A point of `ℝⁿ` lies in the domain of the normalized Euclidean chart exactly when its inverse
normalized coordinates lie in the target of the chart. -/
@[simp]
theorem mem_normalizedChartDomain {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    v ∈ φ.normalizedChartDomain ↔ φ.normalizedCoord.symm v ∈ φ.toChart.target := by
  simp [normalizedChartDomain]

/-- The domain of the normalized Euclidean chart is the target of the normalized chart. -/
theorem coe_normalizedChartDomain :
    (φ.normalizedChartDomain : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
      φ.normalizedChart.target := by
  ext v
  simp

/-- The origin lies in the domain of the normalized Euclidean chart: it is the coordinate of the
centre. -/
theorem zero_mem_normalizedChartDomain :
    (0 : EuclideanSpace ℝ _) ∈ φ.normalizedChartDomain := by
  rw [mem_normalizedChartDomain, map_zero, ← φ.apply_self]
  exact φ.toChart.map_source φ.mem_source

/-- The **normalized Euclidean chart** of a Morse chart: the inverse of the normalized chart, read
on the open subset `TauCeti.MorseChart.normalizedChartDomain` of `ℝⁿ`. It is a local Riemannian
isometry exactly when the metric is Euclidean in the normalized coordinates
(`TauCeti.MorseChart.isLocalRiemannianIsometry_normalizedEuclideanChart_iff`). -/
def normalizedEuclideanChart : φ.normalizedChartDomain → M :=
  (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm.source.domRestrict
    (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm

/-- The normalized Euclidean chart is the inverse chart composed with the inverse normalized
coordinates. -/
theorem normalizedEuclideanChart_apply (v : φ.normalizedChartDomain) :
    φ.normalizedEuclideanChart v = φ.toChart.symm (φ.normalizedCoord.symm v) :=
  (rfl)

/-- The normalized Euclidean chart is the inverse chart composed with the inverse normalized
coordinates, restricted to the domain. -/
theorem normalizedEuclideanChart_eq_comp :
    φ.normalizedEuclideanChart = (φ.toChart.symm ∘ φ.normalizedCoord.symm) ∘
      (Subtype.val : φ.normalizedChartDomain → _) :=
  (rfl)

/-- The normalized Euclidean chart takes values in the source of the chart. -/
theorem normalizedEuclideanChart_mem_source (v : φ.normalizedChartDomain) :
    φ.normalizedEuclideanChart v ∈ φ.toChart.source :=
  φ.toChart.map_target (φ.mem_normalizedChartDomain.1 v.property)

/-- The chart sends a point of the normalized Euclidean chart to its inverse normalized
coordinates. -/
@[simp]
theorem toChart_normalizedEuclideanChart (v : φ.normalizedChartDomain) :
    φ.toChart (φ.normalizedEuclideanChart v) = φ.normalizedCoord.symm v :=
  φ.toChart.right_inv (φ.mem_normalizedChartDomain.1 v.property)

/-- The normalized chart inverts the normalized Euclidean chart. -/
theorem normalizedChart_normalizedEuclideanChart (v : φ.normalizedChartDomain) :
    φ.normalizedChart (φ.normalizedEuclideanChart v) = v := by
  rw [normalizedChart_apply, toChart_normalizedEuclideanChart,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The normalized Euclidean chart sends the origin to the centre of the Morse chart. -/
@[simp]
theorem normalizedEuclideanChart_zero :
    φ.normalizedEuclideanChart ⟨0, φ.zero_mem_normalizedChartDomain⟩ = x := by
  rw [normalizedEuclideanChart_apply, map_zero, φ.toChart_symm_zero]

/-- The normalized Euclidean chart covers exactly the source of the chart. -/
theorem range_normalizedEuclideanChart : range φ.normalizedEuclideanChart = φ.toChart.source :=
  (range_domRestrict _ _).trans
    (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm.image_source_eq_target

/-- **The normalized quadratic model in the normalized Euclidean chart**:
`f (ψ⁻¹ v) = f x - Σ_{i < λ} vᵢ² + Σ_{i ≥ λ} vᵢ²`, where `λ` is the Morse index. -/
theorem eq_quadratic_normalizedEuclideanChart (v : φ.normalizedChartDomain) :
    f (φ.normalizedEuclideanChart v) = f x +
      ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
        (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) i ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart (φ.normalizedEuclideanChart_mem_source v),
    normalizedChart_normalizedEuclideanChart]

/-- **The normalized Euclidean chart is an open embedding** of the open subset `U` of `ℝⁿ` into
`M`. -/
theorem isOpenEmbedding_normalizedEuclideanChart : IsOpenEmbedding φ.normalizedEuclideanChart :=
  (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).symm.isOpenEmbedding_restrict

/-- The normalized Euclidean chart is smooth. -/
theorem contMDiff_normalizedEuclideanChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) ∞
      φ.normalizedEuclideanChart :=
  (contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp_contMDiff
    (φ.normalizedCoord.symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
    fun v ↦ φ.mem_normalizedChartDomain.1 v.property

/-- The differential of the normalized Euclidean chart is that of the inverse chart, applied to
the inverse normalized coordinates. -/
theorem mfderiv_normalizedEuclideanChart_apply (v : φ.normalizedChartDomain)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) v) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.normalizedEuclideanChart v u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.normalizedCoord.symm v)
        (φ.normalizedCoord.symm u) := by
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.normalizedCoord.symm v) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one
      (φ.mem_normalizedChartDomain.1 v.property)
  rw [normalizedEuclideanChart_eq_comp, Manifold.mfderiv_comp_subtype_val_apply, mfderiv_comp _ hψ
    φ.normalizedCoord.symm.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
  exact ContinuousLinearMap.comp_apply _ _ _

/-- The differential of the chart inverts that of the normalized Euclidean chart, read in
normalized coordinates. -/
theorem normalizedCoord_mfderiv_toChart_mfderiv_normalizedEuclideanChart
    (v : φ.normalizedChartDomain)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) v) :
    φ.normalizedCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.normalizedEuclideanChart v u)) = u := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (φ.normalizedCoord.symm v))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.normalizedCoord.symm v)
        (φ.normalizedCoord.symm u)) = φ.normalizedCoord.symm u :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).comp_symm_deriv
      (φ.mem_normalizedChartDomain.1 v.property)) _
  rw [φ.mfderiv_normalizedEuclideanChart_apply, normalizedEuclideanChart_apply, h]
  exact φ.normalizedCoord.apply_symm_apply u

/-- The differential of the normalized Euclidean chart is invertible at every point. -/
theorem isInvertible_mfderiv_normalizedEuclideanChart (v : φ.normalizedChartDomain) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.normalizedEuclideanChart v).IsInvertible := by
  have h : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.normalizedEuclideanChart v =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.normalizedCoord.symm v)).comp
        (φ.normalizedCoord.symm : EuclideanSpace ℝ _ →L[ℝ] E) :=
    ContinuousLinearMap.ext (φ.mfderiv_normalizedEuclideanChart_apply v)
  rw [h]
  exact (isInvertible_mfderiv_chart_symm φ.mem_maximalAtlas_one
    (φ.mem_normalizedChartDomain.1 v.property)).comp ⟨φ.normalizedCoord.symm, rfl⟩

/-- The differential of the normalized Euclidean chart inverts that of the chart, read in
normalized coordinates. -/
theorem mfderiv_normalizedEuclideanChart_normalizedCoord_mfderiv_toChart
    (v : φ.normalizedChartDomain) (u : TangentSpace 𝓘(ℝ, E) (φ.normalizedEuclideanChart v)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) φ.normalizedEuclideanChart v
      (φ.normalizedCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) u)) =
      u := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.toChart (φ.normalizedEuclideanChart v))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) u) = u :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).symm_comp_deriv
      (φ.normalizedEuclideanChart_mem_source v)) u
  have he : φ.normalizedCoord.symm (φ.normalizedCoord
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) u)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) u :=
    φ.normalizedCoord.symm_apply_apply _
  refine (φ.mfderiv_normalizedEuclideanChart_apply v _).trans ?_
  rw [he, ← φ.toChart_normalizedEuclideanChart v]
  exact h

variable [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)]

/-- **The normalized Euclidean chart of a normalized Euclidean Morse chart is a local Riemannian
isometry.** If the metric of `M` is the Euclidean inner product of the normalized coordinates of
the Morse chart on its source, then the inverse normalized chart, read on the open subset of `ℝⁿ`
swept out by the normalized coordinates, preserves the inner products of tangent vectors. -/
theorem IsNormalizedEuclidean.isLocalRiemannianIsometry_normalizedEuclideanChart
    {φ : MorseChart E f x} (hφ : φ.IsNormalizedEuclidean) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.normalizedEuclideanChart where
  contMDiff := φ.contMDiff_normalizedEuclideanChart
  isInvertible_mfderiv := φ.isInvertible_mfderiv_normalizedEuclideanChart
  inner_mfderiv v u w := by
    rw [hφ.inner_eq (φ.normalizedEuclideanChart_mem_source v),
      Manifold.inner_tangentSpace_open_vectorSpace, Manifold.mvfderiv_subtype_val_apply,
      Manifold.mvfderiv_subtype_val_apply,
      φ.normalizedCoord_mfderiv_toChart_mfderiv_normalizedEuclideanChart,
      φ.normalizedCoord_mfderiv_toChart_mfderiv_normalizedEuclideanChart]

/-- **The normalized Euclidean chart is a local Riemannian isometry exactly when the metric is
Euclidean in the normalized coordinates of the Morse chart.** -/
theorem isLocalRiemannianIsometry_normalizedEuclideanChart_iff :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.normalizedEuclideanChart ↔ φ.IsNormalizedEuclidean := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.isLocalRiemannianIsometry_normalizedEuclideanChart⟩
  refine φ.isNormalizedEuclidean_iff.2 fun z hz u w ↦ ?_
  obtain ⟨v, rfl⟩ : z ∈ range φ.normalizedEuclideanChart := φ.range_normalizedEuclideanChart ▸ hz
  -- Write `u` and `w` as the images of their normalized coordinates under the differential of the
  -- normalized Euclidean chart, which preserves inner products.
  have hu := φ.mfderiv_normalizedEuclideanChart_normalizedCoord_mfderiv_toChart v u
  have hw := φ.mfderiv_normalizedEuclideanChart_normalizedCoord_mfderiv_toChart v w
  calc inner ℝ u w
      = inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.normalizedEuclideanChart v
          (φ.normalizedCoord
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) u)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.normalizedEuclideanChart v
          (φ.normalizedCoord
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.normalizedEuclideanChart v) w))) := by
        rw [hu, hw]
    _ = _ := h.inner_mfderiv v _ _
    _ = _ := (Manifold.inner_tangentSpace_open_vectorSpace _ v _ _).trans
        (congrArg₂ (inner ℝ) (Manifold.mvfderiv_subtype_val_apply v _)
          (Manifold.mvfderiv_subtype_val_apply v _))

end MorseChart

end TauCeti
