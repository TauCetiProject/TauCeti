/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Isometric Morse charts

A Morse–Bott chart `φ` of a function `f` at a point `x` (`TauCeti.MorseBottChart`) consists of a
chart `ψ` of the manifold `M`, centred at `x`, and linear coordinates `L` in which
`f = f x + ∑ᵢ wᵢ (L ψ)ᵢ² / 2` with weights `wᵢ ∈ {-1, 0, 1}`; in a Morse chart
(`TauCeti.MorseChart`) all weights are `±1`. Reading the coordinates in Euclidean space
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim M` (`TauCeti.MorseBottChart.euclideanCoord`), the
inverse chart is a map

`TauCeti.MorseBottChart.euclideanChart φ : U → M`, `y ↦ ψ⁻¹ (L⁻¹ y)`,

from the open subset `U = L (ψ (source))` of `ℝⁿ` (`TauCeti.MorseBottChart.euclideanChartDomain`).
It is an open embedding onto the source of the chart
(`TauCeti.MorseBottChart.isOpenEmbedding_euclideanChart`,
`TauCeti.MorseBottChart.range_euclideanChart`), it sends `0` to `x`, and in it `f` is the diagonal
quadratic model `f x + ∑ᵢ wᵢ yᵢ² / 2` (`TauCeti.MorseBottChart.eq_quadratic_euclideanChart`).

When `φ` is a Morse chart and the metric of `M` is Euclidean in it
(`TauCeti.MorseChart.IsEuclidean`), as for the standard metrics built in
`TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric`, this map is a local Riemannian
isometry from `U`, with the Euclidean metric of `ℝⁿ`, to `M`; and conversely
(`TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`). These are the charts in which
Witten's localization of the Witten Laplacian compares it, near each critical point, with the
harmonic oscillator of the quadratic model on Euclidean space.

## Main definitions

* `TauCeti.MorseBottChart.euclideanCoord`: the coordinates of a Morse–Bott chart, valued in `ℝⁿ`.
* `TauCeti.MorseBottChart.euclideanCoordChart`: the chart followed by these coordinates.
* `TauCeti.MorseBottChart.euclideanChartDomain`: the open set of `ℝⁿ` covered by the chart.
* `TauCeti.MorseBottChart.euclideanChart`: the inverse chart, read on that open set.

## Main results

* `TauCeti.MorseBottChart.isOpenEmbedding_euclideanChart`: it is an open embedding onto the
  source.
* `TauCeti.MorseBottChart.eq_quadratic_euclideanChart`: `f` is the diagonal quadratic model in it.
* `TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`: it is a local Riemannian
  isometry exactly when the metric is Euclidean in the Morse chart.
* `IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart`: the
  critical points in a compact set of a function with nondegenerate critical points carry
  isometric Morse charts, with images of pairwise disjoint closures, for some smooth metric.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities, in coordinates near each critical point
  in which the metric is Euclidean).
-/

public section

noncomputable section

open Bundle Function Set Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

namespace MorseBottChart

variable (φ : MorseBottChart E f x)

/-- The coordinates `z ↦ L z` of a Morse–Bott chart, valued in Euclidean space `ℝⁿ`, `n = dim E`. -/
def euclideanCoord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  φ.coordL.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

/-- The Euclidean coordinates are the coordinates of the Morse–Bott chart. -/
@[simp]
theorem ofLp_euclideanCoord (z : E) : (φ.euclideanCoord z).ofLp = φ.coord z := by
  simp [euclideanCoord]

/-- The inverse of the Euclidean coordinates is the inverse of the coordinates. -/
@[simp]
theorem euclideanCoord_symm_apply (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    φ.euclideanCoord.symm y = φ.coord.symm y.ofLp := by
  simp [euclideanCoord, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

/-- The Euclidean coordinates of the inverse coordinates of `v` are `v`, read in `ℝⁿ`. -/
@[simp]
theorem euclideanCoord_coord_symm (v : Fin (Module.finrank ℝ E) → ℝ) :
    φ.euclideanCoord (φ.coord.symm v) = WithLp.toLp 2 v := by
  ext1
  simp

/-- The chart of a Morse–Bott chart, followed by its Euclidean coordinates: an open partial
homeomorphism from `M` to `ℝⁿ`. -/
def euclideanCoordChart :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  φ.toChart.transHomeomorph φ.euclideanCoord.toHomeomorph

/-- The source of the Euclidean coordinate chart is that of the chart. -/
@[simp]
theorem euclideanCoordChart_source : φ.euclideanCoordChart.source = φ.toChart.source :=
  (rfl)

/-- The target of the Euclidean coordinate chart: the points whose inverse coordinates lie in the
target of the chart. -/
@[simp]
theorem euclideanCoordChart_target :
    φ.euclideanCoordChart.target = φ.euclideanCoord.symm ⁻¹' φ.toChart.target :=
  (rfl)

/-- The Euclidean coordinate chart is the chart followed by the Euclidean coordinates. -/
@[simp]
theorem euclideanCoordChart_apply (z : M) :
    φ.euclideanCoordChart z = φ.euclideanCoord (φ.toChart z) :=
  (rfl)

/-- The inverse of the Euclidean coordinate chart is the inverse coordinates followed by the
inverse chart. -/
@[simp]
theorem euclideanCoordChart_symm_apply (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    φ.euclideanCoordChart.symm y = φ.toChart.symm (φ.euclideanCoord.symm y) :=
  (rfl)

/-- The **domain of the Euclidean chart**: the open subset of `ℝⁿ` formed by the Euclidean
coordinates of the points of the chart. -/
def euclideanChartDomain : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨φ.euclideanCoordChart.symm.source, φ.euclideanCoordChart.symm.open_source⟩

/-- A point of `ℝⁿ` lies in the domain of the Euclidean chart exactly when its inverse coordinates
lie in the target of the chart. -/
@[simp]
theorem mem_euclideanChartDomain {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ φ.euclideanChartDomain ↔ φ.euclideanCoord.symm y ∈ φ.toChart.target := by
  simp [euclideanChartDomain, euclideanCoordChart]

/-- The origin lies in the domain of the Euclidean chart: it is the coordinate of the centre. -/
theorem zero_mem_euclideanChartDomain : (0 : EuclideanSpace ℝ _) ∈ φ.euclideanChartDomain := by
  rw [mem_euclideanChartDomain, map_zero, ← φ.apply_self]
  exact φ.toChart.map_source φ.mem_source

/-- The **Euclidean chart** of a Morse–Bott chart: the inverse of the chart, read in Euclidean
coordinates on the open subset `TauCeti.MorseBottChart.euclideanChartDomain` of `ℝⁿ`. For a Morse
chart it is a local Riemannian isometry exactly when the metric is Euclidean in the Morse chart
(`TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`). -/
def euclideanChart : φ.euclideanChartDomain → M :=
  φ.euclideanCoordChart.symm.source.domRestrict φ.euclideanCoordChart.symm

/-- The Euclidean chart is the inverse chart composed with the inverse coordinates. -/
theorem euclideanChart_apply (y : φ.euclideanChartDomain) :
    φ.euclideanChart y = φ.toChart.symm (φ.euclideanCoord.symm y) :=
  (rfl)

/-- The Euclidean chart is the inverse chart composed with the inverse coordinates, restricted to
the domain. -/
theorem euclideanChart_eq_comp :
    φ.euclideanChart = (φ.toChart.symm ∘ φ.euclideanCoord.symm) ∘
      (Subtype.val : φ.euclideanChartDomain → _) :=
  (rfl)

/-- The Euclidean chart takes values in the source of the chart. -/
theorem euclideanChart_mem_source (y : φ.euclideanChartDomain) :
    φ.euclideanChart y ∈ φ.toChart.source :=
  φ.toChart.map_target (φ.mem_euclideanChartDomain.1 y.property)

/-- The chart sends a point of the Euclidean chart to its inverse coordinates. -/
@[simp]
theorem toChart_euclideanChart (y : φ.euclideanChartDomain) :
    φ.toChart (φ.euclideanChart y) = φ.euclideanCoord.symm y :=
  φ.toChart.right_inv (φ.mem_euclideanChartDomain.1 y.property)

/-- The Euclidean coordinates of a point of the Euclidean chart are the point of `ℝⁿ`. -/
theorem euclideanCoord_toChart_euclideanChart (y : φ.euclideanChartDomain) :
    φ.euclideanCoord (φ.toChart (φ.euclideanChart y)) = y := by
  rw [toChart_euclideanChart, ContinuousLinearEquiv.apply_symm_apply]

/-- The Euclidean chart sends the origin to the centre of the Morse–Bott chart. -/
@[simp]
theorem euclideanChart_zero : φ.euclideanChart ⟨0, φ.zero_mem_euclideanChartDomain⟩ = x := by
  rw [euclideanChart_apply, map_zero, φ.toChart_symm_zero]

/-- The Euclidean coordinates of a point of the source lie in the domain of the Euclidean
chart. -/
theorem euclideanCoord_toChart_mem_euclideanChartDomain {z : M} (hz : z ∈ φ.toChart.source) :
    φ.euclideanCoord (φ.toChart z) ∈ φ.euclideanChartDomain := by
  rw [mem_euclideanChartDomain, ContinuousLinearEquiv.symm_apply_apply]
  exact φ.toChart.map_source hz

/-- The Euclidean chart recovers a point of the source from its Euclidean coordinates. -/
theorem euclideanChart_euclideanCoord_toChart {z : M} (hz : z ∈ φ.toChart.source) :
    φ.euclideanChart ⟨_, φ.euclideanCoord_toChart_mem_euclideanChartDomain hz⟩ = z := by
  rw [euclideanChart_apply, ContinuousLinearEquiv.symm_apply_apply, φ.toChart.left_inv hz]

/-- The Euclidean chart covers exactly the source of the chart. -/
theorem range_euclideanChart : range φ.euclideanChart = φ.toChart.source :=
  (range_domRestrict _ _).trans φ.euclideanCoordChart.symm.image_source_eq_target

/-- **The quadratic model in the Euclidean chart**: `f (φ y) = f x + ∑ᵢ wᵢ yᵢ² / 2`. -/
theorem eq_quadratic_euclideanChart (y : φ.euclideanChartDomain) :
    f (φ.euclideanChart y) = f x + diagonalQuadratic φ.weight (y : EuclideanSpace ℝ _).ofLp := by
  rw [φ.eq_quadratic _ (φ.euclideanChart_mem_source y), toChart_euclideanChart,
    euclideanCoord_symm_apply, LinearEquiv.apply_symm_apply, diagonalQuadratic_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The Euclidean chart is an open embedding** of the open subset `U` of `ℝⁿ` into `M`. -/
theorem isOpenEmbedding_euclideanChart : IsOpenEmbedding φ.euclideanChart :=
  φ.euclideanCoordChart.symm.isOpenEmbedding_restrict

/-- The Euclidean chart is smooth. -/
theorem contMDiff_euclideanChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) ∞ φ.euclideanChart :=
  (contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp_contMDiff
    (φ.euclideanCoord.symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
    fun y ↦ φ.mem_euclideanChartDomain.1 y.property

/-- The differential of the Euclidean chart is that of the inverse chart, applied to the inverse
coordinates. -/
theorem mfderiv_euclideanChart_apply (y : φ.euclideanChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.euclideanChart y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y)
        (φ.euclideanCoord.symm v) := by
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one
      (φ.mem_euclideanChartDomain.1 y.property)
  rw [euclideanChart_eq_comp, Manifold.mfderiv_comp_subtype_val_apply, mfderiv_comp _ hψ
    φ.euclideanCoord.symm.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
  exact ContinuousLinearMap.comp_apply _ _ _

/-- The differential of the Euclidean chart is that of the inverse chart, precomposed with the
inverse coordinates. -/
theorem mfderiv_euclideanChart (y : φ.euclideanChartDomain) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) φ.euclideanChart y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y)).comp
        (φ.euclideanCoord.symm : EuclideanSpace ℝ _ →L[ℝ] E) := by
  ext v
  -- The right side applied to `v` is `ContinuousLinearMap.comp_apply`, which holds by `rfl`.
  exact φ.mfderiv_euclideanChart_apply y v

/-- The differential of the chart inverts that of the Euclidean chart, read in Euclidean
coordinates. -/
theorem euclideanCoord_mfderiv_toChart_mfderiv_euclideanChart (y : φ.euclideanChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.euclideanChart y v)) = v := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (φ.euclideanCoord.symm y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y)
        (φ.euclideanCoord.symm v)) = φ.euclideanCoord.symm v :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).comp_symm_deriv
      (φ.mem_euclideanChartDomain.1 y.property)) _
  rw [φ.mfderiv_euclideanChart_apply, euclideanChart_apply, h]
  exact φ.euclideanCoord.apply_symm_apply v

/-- The coordinates of the differential of the chart invert the differential of the Euclidean
chart. -/
theorem coord_mfderiv_toChart_mfderiv_euclideanChart (y : φ.euclideanChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.euclideanChart y v)) =
      (v : EuclideanSpace ℝ _).ofLp :=
  (φ.ofLp_euclideanCoord _).symm.trans
    (congrArg WithLp.ofLp (φ.euclideanCoord_mfderiv_toChart_mfderiv_euclideanChart y v))

/-- The differential of the Euclidean chart is invertible at every point. -/
theorem isInvertible_mfderiv_euclideanChart (y : φ.euclideanChartDomain) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.euclideanChart y).IsInvertible := by
  rw [mfderiv_euclideanChart]
  exact (isInvertible_mfderiv_chart_symm φ.mem_maximalAtlas_one
    (φ.mem_euclideanChartDomain.1 y.property)).comp ⟨φ.euclideanCoord.symm, rfl⟩

/-- The differential of the Euclidean chart inverts that of the chart, read in Euclidean
coordinates. -/
theorem mfderiv_euclideanChart_euclideanCoord_mfderiv_toChart (y : φ.euclideanChartDomain)
    (u : TangentSpace 𝓘(ℝ, E) (φ.euclideanChart y)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) φ.euclideanChart y
      (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) u)) = u := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.toChart (φ.euclideanChart y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) u) = u :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).symm_comp_deriv
      (φ.euclideanChart_mem_source y)) u
  have he : φ.euclideanCoord.symm (φ.euclideanCoord
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) u)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) u :=
    φ.euclideanCoord.symm_apply_apply _
  refine (φ.mfderiv_euclideanChart_apply y _).trans ?_
  rw [he, ← φ.toChart_euclideanChart y]
  exact h

end MorseBottChart

namespace MorseChart

variable (φ : MorseChart E f x) [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)]

/-- **The Euclidean chart of a Euclidean Morse chart is a local Riemannian isometry.** If the
metric of `M` is the dot product of the coordinates of the Morse chart on its source, then the
inverse chart, read on the open subset of `ℝⁿ` swept out by the coordinates, preserves the inner
products of tangent vectors. -/
theorem IsEuclidean.isLocalRiemannianIsometry_euclideanChart {φ : MorseChart E f x}
    (hφ : φ.IsEuclidean) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.euclideanChart where
  contMDiff := φ.contMDiff_euclideanChart
  isInvertible_mfderiv := φ.isInvertible_mfderiv_euclideanChart
  inner_mfderiv y v w := by
    rw [hφ.inner_eq (φ.euclideanChart_mem_source y),
      Manifold.inner_tangentSpace_open_euclideanSpace]
    exact congrArg₂ (· ⬝ᵥ ·) (φ.coord_mfderiv_toChart_mfderiv_euclideanChart y v)
      (φ.coord_mfderiv_toChart_mfderiv_euclideanChart y w)

/-- **The Euclidean chart is a local Riemannian isometry exactly when the metric is Euclidean in
the Morse chart.** -/
theorem isLocalRiemannianIsometry_euclideanChart_iff :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.euclideanChart ↔ φ.IsEuclidean := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.isLocalRiemannianIsometry_euclideanChart⟩
  refine φ.isEuclidean_iff.2 fun z hz u w ↦ ?_
  obtain ⟨y, rfl⟩ : z ∈ range φ.euclideanChart := φ.range_euclideanChart ▸ hz
  -- Write `u` and `w` as the images of their coordinates under the differential of the
  -- Euclidean chart, which preserves inner products.
  have hu := φ.mfderiv_euclideanChart_euclideanCoord_mfderiv_toChart y u
  have hw := φ.mfderiv_euclideanChart_euclideanCoord_mfderiv_toChart y w
  calc inner ℝ u w
      = inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.euclideanChart y
          (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) u)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.euclideanChart y
          (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart y) w))) := by
        rw [hu, hw]
    _ = _ := h.inner_mfderiv y _ _
    _ = _ := Manifold.inner_tangentSpace_open_euclideanSpace _ y _ _
    _ = _ := congrArg₂ (· ⬝ᵥ ·) (φ.ofLp_euclideanCoord _) (φ.ofLp_euclideanCoord _)

end MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}

/-- **Isometric Morse charts at the critical points in a compact set.** Let `K` be a compact
subset of a Hausdorff σ-compact manifold and let `f` be smooth, with nondegenerate critical points
in `K`. Then there are a smooth Riemannian metric and Morse charts `φ c` at the critical points `c`
in `K`, whose images have pairwise disjoint closures, such that every Euclidean chart
`(φ c).euclideanChart`, from an open subset of `ℝⁿ` onto the source of `φ c`, is a local
Riemannian isometry for this metric. In it `f` is the diagonal quadratic model
(`TauCeti.MorseBottChart.eq_quadratic_euclideanChart`). -/
theorem _root_.IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart
    [T2Space M] [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hnd : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y),
      ∃ φ : ∀ c : ↥(criticalPoints 𝓘(ℝ, E) f ∩ K), MorseChart E f c,
        (letI : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
          ∀ c, IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            𝓘(ℝ, E) (φ c).euclideanChart) ∧
          Pairwise (Disjoint on fun c ↦ closure (range (φ c).euclideanChart)) := by
  obtain ⟨g, φ, hφ, hdisj⟩ := hK.exists_contMDiffRiemannianMetric_inner_eq_euclideanForm hf hnd
  let : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, φ, fun c ↦ ((φ c).isEuclidean_iff_euclideanForm.2 fun y hy v w ↦ ?_)
    |>.isLocalRiemannianIsometry_euclideanChart, ?_⟩
  · rw [g.inner_eq, hφ c y hy]
  · simpa only [MorseBottChart.range_euclideanChart] using hdisj

end TauCeti
