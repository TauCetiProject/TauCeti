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
(`TauCeti.MorseChart`) all weights are `±1`. Given linear coordinates `L : E ≃L[ℝ] ℝⁿ` on the
model space, valued in Euclidean space `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim M`, the inverse
chart, read in these coordinates, is a map

`TauCeti.MorseBottChart.euclideanChart φ L : U → M`, `y ↦ ψ⁻¹ (L⁻¹ y)`,

from the open subset `U = L (ψ (source))` of `ℝⁿ`
(`TauCeti.MorseBottChart.euclideanChartDomain`). It is an open embedding onto the source of the
chart (`TauCeti.MorseBottChart.isOpenEmbedding_euclideanChart`,
`TauCeti.MorseBottChart.range_euclideanChart`) and sends `0` to `x`. It is a local Riemannian
isometry from `U`, with the Euclidean metric of `ℝⁿ`, to `M` exactly when the metric of `M` is the
Euclidean inner product of the coordinates `L ∘ dψ`
(`TauCeti.MorseBottChart.isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq`).

In the coordinates `L` of the Morse–Bott chart, read in `ℝⁿ`
(`TauCeti.MorseBottChart.euclideanCoord`), `f` is the diagonal quadratic model
`f x + ∑ᵢ wᵢ yᵢ² / 2` (`TauCeti.MorseBottChart.eq_quadratic_euclideanChart`). When `φ` is a Morse
chart and the metric of `M` is Euclidean in it (`TauCeti.MorseChart.IsEuclidean`), as for the
standard metrics built in `TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric`, the
Euclidean chart in these coordinates is a local Riemannian isometry; and conversely
(`TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`). These are the charts in which
Witten's localization of the Witten Laplacian compares it, near each critical point, with the
harmonic oscillator of the quadratic model on Euclidean space.

## Main definitions

* `TauCeti.MorseBottChart.euclideanCoord`: the coordinates of a Morse–Bott chart, valued in `ℝⁿ`.
* `TauCeti.MorseBottChart.euclideanChartDomain`: the open set of `ℝⁿ` covered by the chart, in
  given linear coordinates.
* `TauCeti.MorseBottChart.euclideanChart`: the inverse chart, read on that open set.

## Main results

* `TauCeti.MorseBottChart.isOpenEmbedding_euclideanChart`: it is an open embedding onto the
  source.
* `TauCeti.MorseBottChart.isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq`: it is a
  local Riemannian isometry exactly when the metric is Euclidean in its coordinates.
* `TauCeti.MorseBottChart.eq_quadratic_euclideanChart`: `f` is the diagonal quadratic model in the
  Euclidean coordinates of the chart.
* `TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`: the Euclidean chart in these
  coordinates is a local Riemannian isometry exactly when the metric is Euclidean in the Morse
  chart.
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

variable (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))

/-- The **domain of the Euclidean chart** in linear coordinates `L : E ≃L[ℝ] ℝⁿ`: the open subset
`L (ψ (source))` of `ℝⁿ` formed by the coordinates `L ∘ ψ` of the points of the chart `ψ`. -/
def euclideanChartDomain : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨(φ.toChart.transHomeomorph L.toHomeomorph).symm.source,
    (φ.toChart.transHomeomorph L.toHomeomorph).symm.open_source⟩

/-- A point of `ℝⁿ` lies in the domain of the Euclidean chart exactly when its inverse coordinates
lie in the target of the chart. -/
@[simp]
theorem mem_euclideanChartDomain {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ φ.euclideanChartDomain L ↔ L.symm y ∈ φ.toChart.target := by
  simp [euclideanChartDomain]

/-- The origin lies in the domain of the Euclidean chart: it is the coordinate of the centre. -/
theorem zero_mem_euclideanChartDomain : (0 : EuclideanSpace ℝ _) ∈ φ.euclideanChartDomain L := by
  rw [mem_euclideanChartDomain, map_zero, ← φ.apply_self]
  exact φ.toChart.map_source φ.mem_source

/-- The **Euclidean chart** of a Morse–Bott chart in linear coordinates `L : E ≃L[ℝ] ℝⁿ`: the
inverse of the chart `ψ`, read in the coordinates `L` on the open subset
`TauCeti.MorseBottChart.euclideanChartDomain` of `ℝⁿ`. It is a local Riemannian isometry exactly
when the metric is the Euclidean inner product of the coordinates `L ∘ dψ`
(`TauCeti.MorseBottChart.isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq`). For a
Morse chart, `L` is typically the Euclidean coordinates `TauCeti.MorseBottChart.euclideanCoord`,
in which `f` is the diagonal quadratic model with weights `±1`
(`TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_iff`), or the normalized
coordinates `TauCeti.MorseChart.normalizedCoord`, in which it has weights `±2`. -/
def euclideanChart : φ.euclideanChartDomain L → M :=
  (φ.toChart.transHomeomorph L.toHomeomorph).symm.source.domRestrict
    (φ.toChart.transHomeomorph L.toHomeomorph).symm

/-- The Euclidean chart is the inverse chart composed with the inverse coordinates. -/
theorem euclideanChart_apply (y : φ.euclideanChartDomain L) :
    φ.euclideanChart L y = φ.toChart.symm (L.symm y) :=
  (rfl)

/-- The Euclidean chart is the inverse chart composed with the inverse coordinates, restricted to
the domain. -/
theorem euclideanChart_eq_comp :
    φ.euclideanChart L = (φ.toChart.symm ∘ L.symm) ∘
      (Subtype.val : φ.euclideanChartDomain L → _) :=
  (rfl)

/-- The Euclidean chart takes values in the source of the chart. -/
theorem euclideanChart_mem_source (y : φ.euclideanChartDomain L) :
    φ.euclideanChart L y ∈ φ.toChart.source :=
  φ.toChart.map_target ((φ.mem_euclideanChartDomain L).1 y.property)

/-- The chart sends a point of the Euclidean chart to its inverse coordinates. -/
@[simp]
theorem toChart_euclideanChart (y : φ.euclideanChartDomain L) :
    φ.toChart (φ.euclideanChart L y) = L.symm y :=
  φ.toChart.right_inv ((φ.mem_euclideanChartDomain L).1 y.property)

/-- The Euclidean chart sends the origin to the centre of the Morse–Bott chart. -/
@[simp]
theorem euclideanChart_zero :
    φ.euclideanChart L ⟨0, φ.zero_mem_euclideanChartDomain L⟩ = x := by
  rw [euclideanChart_apply, map_zero, φ.toChart_symm_zero]

/-- The Euclidean chart covers exactly the source of the chart. -/
theorem range_euclideanChart : range (φ.euclideanChart L) = φ.toChart.source :=
  (range_domRestrict _ _).trans
    (φ.toChart.transHomeomorph L.toHomeomorph).symm.image_source_eq_target

/-- **The quadratic model in the Euclidean chart**: in the Euclidean coordinates,
`f (φ y) = f x + ∑ᵢ wᵢ yᵢ² / 2`. -/
theorem eq_quadratic_euclideanChart (y : φ.euclideanChartDomain φ.euclideanCoord) :
    f (φ.euclideanChart φ.euclideanCoord y) =
      f x + diagonalQuadratic φ.weight (y : EuclideanSpace ℝ _).ofLp := by
  rw [φ.eq_quadratic _ (φ.euclideanChart_mem_source _ y), toChart_euclideanChart,
    euclideanCoord_symm_apply, LinearEquiv.apply_symm_apply, diagonalQuadratic_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The Euclidean chart is an open embedding** of the open subset `U` of `ℝⁿ` into `M`. -/
theorem isOpenEmbedding_euclideanChart : IsOpenEmbedding (φ.euclideanChart L) :=
  (φ.toChart.transHomeomorph L.toHomeomorph).symm.isOpenEmbedding_restrict

/-- The Euclidean chart is smooth. -/
theorem contMDiff_euclideanChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) ∞ (φ.euclideanChart L) :=
  (contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp_contMDiff
    (L.symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
    fun y ↦ (φ.mem_euclideanChartDomain L).1 y.property

/-- The differential of the Euclidean chart is that of the inverse chart, applied to the inverse
coordinates. -/
theorem mfderiv_euclideanChart_apply (y : φ.euclideanChartDomain L)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) (φ.euclideanChart L) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (L.symm y) (L.symm v) := by
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (L.symm y) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one
      ((φ.mem_euclideanChartDomain L).1 y.property)
  rw [euclideanChart_eq_comp, Manifold.mfderiv_comp_subtype_val_apply, mfderiv_comp _ hψ
    L.symm.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
  exact ContinuousLinearMap.comp_apply _ _ _

/-- The differential of the Euclidean chart is that of the inverse chart, precomposed with the
inverse coordinates. -/
theorem mfderiv_euclideanChart (y : φ.euclideanChartDomain L) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) (φ.euclideanChart L) y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (L.symm y)).comp
        (L.symm : EuclideanSpace ℝ _ →L[ℝ] E) := by
  ext v
  -- The right side applied to `v` is `ContinuousLinearMap.comp_apply`, which holds by `rfl`.
  exact φ.mfderiv_euclideanChart_apply L y v

/-- The differential of the chart inverts that of the Euclidean chart, read in the coordinates
`L`. -/
theorem apply_mfderiv_toChart_mfderiv_euclideanChart (y : φ.euclideanChartDomain L)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) (φ.euclideanChart L) y v)) = v := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (L.symm y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (L.symm y) (L.symm v)) = L.symm v :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).comp_symm_deriv
      ((φ.mem_euclideanChartDomain L).1 y.property)) _
  rw [φ.mfderiv_euclideanChart_apply, euclideanChart_apply, h]
  exact L.apply_symm_apply v

/-- The coordinates of the differential of the chart invert the differential of the Euclidean
chart in the Euclidean coordinates. -/
theorem coord_mfderiv_toChart_mfderiv_euclideanChart
    (y : φ.euclideanChartDomain φ.euclideanCoord)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart φ.euclideanCoord y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) (φ.euclideanChart φ.euclideanCoord) y v)) =
      (v : EuclideanSpace ℝ _).ofLp :=
  (φ.ofLp_euclideanCoord _).symm.trans
    (congrArg WithLp.ofLp (φ.apply_mfderiv_toChart_mfderiv_euclideanChart _ y v))

/-- The differential of the Euclidean chart is invertible at every point. -/
theorem isInvertible_mfderiv_euclideanChart (y : φ.euclideanChartDomain L) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      (φ.euclideanChart L) y).IsInvertible := by
  rw [mfderiv_euclideanChart]
  exact (isInvertible_mfderiv_chart_symm φ.mem_maximalAtlas_one
    ((φ.mem_euclideanChartDomain L).1 y.property)).comp ⟨L.symm, rfl⟩

/-- The differential of the Euclidean chart inverts that of the chart, read in the coordinates
`L`. -/
theorem mfderiv_euclideanChart_apply_mfderiv_toChart (y : φ.euclideanChartDomain L)
    (u : TangentSpace 𝓘(ℝ, E) (φ.euclideanChart L y)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) (φ.euclideanChart L) y
      (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) u)) = u := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.toChart (φ.euclideanChart L y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) u) = u :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).symm_comp_deriv
      (φ.euclideanChart_mem_source L y)) u
  have he : L.symm (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) u)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) u :=
    L.symm_apply_apply _
  refine (φ.mfderiv_euclideanChart_apply L y _).trans ?_
  rw [he, ← φ.toChart_euclideanChart L y]
  exact h

/-- **The Euclidean chart is a local Riemannian isometry exactly when the metric is Euclidean in
the coordinates.** The Euclidean chart of `φ` in linear coordinates `L` preserves the inner
products of tangent vectors exactly when, on the source of the chart `ψ`, the metric of `M` is the
Euclidean inner product of `L ∘ dψ`. -/
theorem isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq
    [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)] :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      (φ.euclideanChart L) ↔
    ∀ z ∈ φ.toChart.source, ∀ u w : TangentSpace 𝓘(ℝ, E) z,
      inner ℝ u w = inner ℝ (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z u))
        (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z w)) := by
  refine ⟨fun h z hz u w ↦ ?_, fun h ↦ ⟨φ.contMDiff_euclideanChart L,
    φ.isInvertible_mfderiv_euclideanChart L, fun y v w ↦ ?_⟩⟩
  · obtain ⟨y, rfl⟩ : z ∈ range (φ.euclideanChart L) := (φ.range_euclideanChart L).symm ▸ hz
    -- Write `u` and `w` as the images of their coordinates under the differential of the
    -- Euclidean chart, which preserves inner products.
    have hu := φ.mfderiv_euclideanChart_apply_mfderiv_toChart L y u
    have hw := φ.mfderiv_euclideanChart_apply_mfderiv_toChart L y w
    calc inner ℝ u w
        = inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) (φ.euclideanChart L) y
            (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) u)))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) (φ.euclideanChart L) y
            (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.euclideanChart L y) w))) := by
          rw [hu, hw]
      _ = _ := h.inner_mfderiv y _ _
      _ = _ := (Manifold.inner_tangentSpace_open_vectorSpace _ y _ _).trans
          (congrArg₂ (inner ℝ) (Manifold.mvfderiv_subtype_val_apply y _)
            (Manifold.mvfderiv_subtype_val_apply y _))
  · rw [h _ (φ.euclideanChart_mem_source L y), Manifold.inner_tangentSpace_open_vectorSpace,
      Manifold.mvfderiv_subtype_val_apply, Manifold.mvfderiv_subtype_val_apply,
      φ.apply_mfderiv_toChart_mfderiv_euclideanChart,
      φ.apply_mfderiv_toChart_mfderiv_euclideanChart]

end MorseBottChart

namespace MorseChart

variable (φ : MorseChart E f x) [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)]

/-- **The Euclidean chart is a local Riemannian isometry exactly when the metric is Euclidean in
the Morse chart.** -/
theorem isLocalRiemannianIsometry_euclideanChart_iff :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      (φ.euclideanChart φ.euclideanCoord) ↔ φ.IsEuclidean := by
  rw [MorseBottChart.isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq, isEuclidean_iff]
  refine forall₂_congr fun z _ ↦ forall₂_congr fun u w ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact Iff.of_eq (congrArg (inner ℝ u w = ·) (congrArg₂ (· ⬝ᵥ ·)
    (φ.ofLp_euclideanCoord _) (φ.ofLp_euclideanCoord _)))

/-- **The Euclidean chart of a Euclidean Morse chart is a local Riemannian isometry.** If the
metric of `M` is the dot product of the coordinates of the Morse chart on its source, then the
inverse chart, read on the open subset of `ℝⁿ` swept out by the coordinates, preserves the inner
products of tangent vectors. -/
theorem IsEuclidean.isLocalRiemannianIsometry_euclideanChart {φ : MorseChart E f x}
    (hφ : φ.IsEuclidean) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      (φ.euclideanChart φ.euclideanCoord) :=
  φ.isLocalRiemannianIsometry_euclideanChart_iff.2 hφ

end MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}

/-- **Isometric Morse charts at the critical points in a compact set.** Let `K` be a compact
subset of a Hausdorff σ-compact manifold and let `f` be smooth, with nondegenerate critical points
in `K`. Then there are a smooth Riemannian metric and Morse charts `φ c` at the critical points `c`
in `K`, whose images have pairwise disjoint closures, such that every Euclidean chart
`(φ c).euclideanChart (φ c).euclideanCoord` in the Euclidean coordinates, from an open subset of
`ℝⁿ` onto the source of `φ c`, is a local Riemannian isometry for this metric. In it `f` is the
diagonal quadratic model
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
            𝓘(ℝ, E) ((φ c).euclideanChart (φ c).euclideanCoord)) ∧
          Pairwise (Disjoint on fun c ↦
            closure (range ((φ c).euclideanChart (φ c).euclideanCoord))) := by
  obtain ⟨g, φ, hφ, hdisj⟩ := hK.exists_contMDiffRiemannianMetric_inner_eq_euclideanForm hf hnd
  let : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, φ, fun c ↦ ((φ c).isEuclidean_iff_euclideanForm.2 fun y hy v w ↦ ?_)
    |>.isLocalRiemannianIsometry_euclideanChart, ?_⟩
  · rw [g.inner_eq, hφ c y hy]
  · simpa only [MorseBottChart.range_euclideanChart] using hdisj

end TauCeti
