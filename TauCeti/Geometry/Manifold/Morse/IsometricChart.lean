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

A Morse chart `φ` of a function `f` at a critical point `x` (`TauCeti.MorseChart`) consists of a
chart `ψ` of the manifold `M`, centred at `x`, and linear coordinates `L` in which
`f = f x + ∑ᵢ wᵢ (L ψ)ᵢ² / 2` with weights `wᵢ = ±1`. Reading the coordinates in Euclidean space
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim M` (`TauCeti.MorseChart.euclideanCoord`), the inverse
chart is a map

`TauCeti.MorseChart.isometricChart φ : U → M`, `y ↦ ψ⁻¹ (L⁻¹ y)`,

from the open subset `U = L (ψ (source))` of `ℝⁿ` (`TauCeti.MorseChart.isometricChartDomain`). It
is an open embedding onto the source of the chart
(`TauCeti.MorseChart.isOpenEmbedding_isometricChart`,
`TauCeti.MorseChart.range_isometricChart`), it sends `0` to `x`, and in it `f` is the diagonal
quadratic model `f x + ∑ᵢ wᵢ yᵢ² / 2` (`TauCeti.MorseChart.apply_isometricChart`).

When the metric of `M` is Euclidean in the Morse chart (`TauCeti.MorseChart.IsEuclidean`), as for
the standard metrics built in `TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric`,
this map is a local Riemannian isometry from `U`, with the Euclidean metric of `ℝⁿ`, to `M`; and
conversely (`TauCeti.MorseChart.isLocalRiemannianIsometry_isometricChart_iff`). These are the
charts in which Witten's localization of the Witten Laplacian compares it, near each critical
point, with the harmonic oscillator of the quadratic model on Euclidean space.

## Main definitions

* `TauCeti.MorseChart.euclideanCoord`: the coordinates of a Morse chart, valued in `ℝⁿ`.
* `TauCeti.MorseChart.isometricChartDomain`: the open set of `ℝⁿ` covered by the chart.
* `TauCeti.MorseChart.isometricChart`: the inverse chart, read on that open set.

## Main results

* `TauCeti.MorseChart.isOpenEmbedding_isometricChart`: it is an open embedding onto the source.
* `TauCeti.MorseChart.apply_isometricChart`: `f` is the diagonal quadratic model in it.
* `TauCeti.MorseChart.isLocalRiemannianIsometry_isometricChart_iff`: it is a local Riemannian
  isometry exactly when the metric is Euclidean in the Morse chart.
* `IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_isometricChart`: the
  critical points in a compact set of a function with nondegenerate critical points carry
  isometric Morse charts, with images of pairwise disjoint closures, for some smooth metric.
* `TauCeti.Manifold.inner_tangentSpace_open_euclideanSpace`: on an open subset of `ℝⁿ` the
  inherited tangent inner product is the dot product of the coordinates.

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

/-- On an open subset of Euclidean space, the tangent inner product inherited from the ambient
space is the dot product of the coordinates. -/
theorem Manifold.inner_tangentSpace_open_euclideanSpace {ι : Type*} [Fintype ι]
    (U : Opens (EuclideanSpace ℝ ι)) (y : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ι) y) :
    inner ℝ v w = (v : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (w : EuclideanSpace ℝ ι).ofLp := by
  rw [Manifold.inner_tangentSpace_open, Manifold.tangentSpaceOpenEquiv_apply,
    Manifold.tangentSpaceOpenEquiv_apply]
  -- The metric of Euclidean space on its tangent spaces is its inner product.
  refine (EuclideanSpace.inner_eq_star_dotProduct (v : EuclideanSpace ℝ ι) w).trans ?_
  rw [star_trivial, dotProduct_comm]

namespace MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} (φ : MorseChart E f x)

/-- The coordinates `z ↦ L z` of a Morse chart, valued in Euclidean space `ℝⁿ`, `n = dim E`. -/
def euclideanCoord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  φ.coordL.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

/-- The Euclidean coordinates are the coordinates of the Morse chart. -/
@[simp]
theorem ofLp_euclideanCoord (z : E) : (φ.euclideanCoord z).ofLp = φ.coord z := by
  simp [euclideanCoord]

/-- The inverse of the Euclidean coordinates is the inverse of the coordinates. -/
@[simp]
theorem euclideanCoord_symm_apply (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    φ.euclideanCoord.symm y = φ.coord.symm y.ofLp := by
  simp [euclideanCoord, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

/-- The **domain of the isometric chart**: the open subset of `ℝⁿ` formed by the Euclidean
coordinates of the points of the chart. -/
def isometricChartDomain : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨φ.euclideanCoord '' φ.toChart.target,
    φ.euclideanCoord.toHomeomorph.isOpenMap _ φ.toChart.open_target⟩

/-- A point of `ℝⁿ` lies in the domain of the isometric chart exactly when its inverse coordinates
lie in the target of the chart. -/
theorem mem_isometricChartDomain {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ φ.isometricChartDomain ↔ φ.euclideanCoord.symm y ∈ φ.toChart.target := by
  change y ∈ φ.euclideanCoord '' φ.toChart.target ↔ _
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage]

/-- The origin lies in the domain of the isometric chart: it is the coordinate of the centre. -/
theorem zero_mem_isometricChartDomain : (0 : EuclideanSpace ℝ _) ∈ φ.isometricChartDomain := by
  rw [mem_isometricChartDomain, map_zero, ← φ.apply_self]
  exact φ.toChart.map_source φ.mem_source

/-- The **isometric Morse chart**: the inverse of a Morse chart, read in Euclidean coordinates on
the open subset `TauCeti.MorseChart.isometricChartDomain` of `ℝⁿ`. -/
def isometricChart (y : φ.isometricChartDomain) : M :=
  φ.toChart.symm (φ.euclideanCoord.symm y)

/-- The isometric chart is the inverse chart composed with the inverse coordinates. -/
theorem isometricChart_apply (y : φ.isometricChartDomain) :
    φ.isometricChart y = φ.toChart.symm (φ.euclideanCoord.symm y) :=
  (rfl)

/-- The isometric chart takes values in the source of the chart. -/
theorem isometricChart_mem_source (y : φ.isometricChartDomain) :
    φ.isometricChart y ∈ φ.toChart.source :=
  φ.toChart.map_target (φ.mem_isometricChartDomain.1 y.property)

/-- The chart sends a point of the isometric chart to its inverse coordinates. -/
@[simp]
theorem toChart_isometricChart (y : φ.isometricChartDomain) :
    φ.toChart (φ.isometricChart y) = φ.euclideanCoord.symm y :=
  φ.toChart.right_inv (φ.mem_isometricChartDomain.1 y.property)

/-- The Euclidean coordinates of a point of the isometric chart are the point of `ℝⁿ`. -/
theorem euclideanCoord_toChart_isometricChart (y : φ.isometricChartDomain) :
    φ.euclideanCoord (φ.toChart (φ.isometricChart y)) = y := by
  rw [toChart_isometricChart, ContinuousLinearEquiv.apply_symm_apply]

/-- The isometric chart sends the origin to the centre of the Morse chart. -/
@[simp]
theorem isometricChart_zero : φ.isometricChart ⟨0, φ.zero_mem_isometricChartDomain⟩ = x := by
  rw [isometricChart_apply, map_zero, φ.toMorseBottChart.toChart_symm_zero]

/-- The Euclidean coordinates of a point of the source lie in the domain of the isometric
chart. -/
theorem euclideanCoord_toChart_mem_isometricChartDomain {z : M} (hz : z ∈ φ.toChart.source) :
    φ.euclideanCoord (φ.toChart z) ∈ φ.isometricChartDomain :=
  ⟨φ.toChart z, φ.toChart.map_source hz, rfl⟩

/-- The isometric chart recovers a point of the source from its Euclidean coordinates. -/
theorem isometricChart_euclideanCoord_toChart {z : M} (hz : z ∈ φ.toChart.source) :
    φ.isometricChart ⟨_, φ.euclideanCoord_toChart_mem_isometricChartDomain hz⟩ = z := by
  rw [isometricChart_apply, ContinuousLinearEquiv.symm_apply_apply, φ.toChart.left_inv hz]

/-- The isometric chart covers exactly the source of the chart. -/
theorem range_isometricChart : range φ.isometricChart = φ.toChart.source :=
  Subset.antisymm (range_subset_iff.2 φ.isometricChart_mem_source) fun _ hz ↦
    ⟨_, φ.isometricChart_euclideanCoord_toChart hz⟩

/-- **The quadratic model in the isometric chart**: `f (φ y) = f x + ∑ᵢ wᵢ yᵢ² / 2`. -/
theorem apply_isometricChart (y : φ.isometricChartDomain) :
    f (φ.isometricChart y) = f x + diagonalQuadratic φ.weight (y : EuclideanSpace ℝ _).ofLp := by
  rw [φ.eq_quadratic _ (φ.isometricChart_mem_source y), toChart_isometricChart,
    euclideanCoord_symm_apply, LinearEquiv.apply_symm_apply, diagonalQuadratic_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The isometric chart is injective. -/
theorem isometricChart_injective : Injective φ.isometricChart := fun y y' h ↦ Subtype.ext <| by
  rw [← φ.euclideanCoord_toChart_isometricChart y, h, φ.euclideanCoord_toChart_isometricChart]

/-- The isometric chart is continuous. -/
theorem continuous_isometricChart : Continuous φ.isometricChart :=
  φ.toChart.continuousOn_symm.comp_continuous
    (φ.euclideanCoord.symm.continuous.comp continuous_subtypeVal)
    fun y ↦ φ.mem_isometricChartDomain.1 y.property

/-- **The isometric chart is an open embedding** of the open subset `U` of `ℝⁿ` into `M`. -/
theorem isOpenEmbedding_isometricChart : IsOpenEmbedding φ.isometricChart := by
  refine .of_continuous_injective_isOpenMap φ.continuous_isometricChart
    φ.isometricChart_injective fun W hW ↦ ?_
  -- The image of `W` is the preimage, under the chart restricted to its source, of the open
  -- set of inverse coordinates of the points of `W`.
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
  have himage : φ.isometricChart '' (Subtype.val ⁻¹' W') =
      φ.toChart.source ∩ (φ.euclideanCoord ∘ φ.toChart) ⁻¹' W' := by
    ext z
    refine ⟨?_, fun ⟨hz, hzW⟩ ↦ ⟨_, hzW, φ.isometricChart_euclideanCoord_toChart hz⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨φ.isometricChart_mem_source y, by
      rwa [mem_preimage, comp_apply, euclideanCoord_toChart_isometricChart]⟩
  rw [himage]
  exact (φ.euclideanCoord.continuous.comp_continuousOn φ.toChart.continuousOn)
    |>.isOpen_inter_preimage φ.toChart.open_source hW'

/-- The isometric chart is smooth. -/
theorem contMDiff_isometricChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) ∞ φ.isometricChart :=
  (contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp_contMDiff
    (φ.euclideanCoord.symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
    fun y ↦ φ.mem_isometricChartDomain.1 y.property

/-- The differential of the isometric chart is that of the inverse chart, precomposed with the
inverse coordinates. -/
theorem mfderiv_isometricChart_apply (y : φ.isometricChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.isometricChart y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y)
        (φ.euclideanCoord.symm v) := by
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one
      (φ.mem_isometricChartDomain.1 y.property)
  change mfderiv _ _ ((φ.toChart.symm ∘ φ.euclideanCoord.symm) ∘
    (Subtype.val : φ.isometricChartDomain → _)) y v = _
  rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_comp _ hψ
    φ.euclideanCoord.symm.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
  rfl

/-- The differential of the chart inverts that of the isometric chart, read in Euclidean
coordinates. -/
theorem euclideanCoord_mfderiv_toChart_mfderiv_isometricChart (y : φ.isometricChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.isometricChart y v)) = v := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (φ.euclideanCoord.symm y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.euclideanCoord.symm y)
        (φ.euclideanCoord.symm v)) = φ.euclideanCoord.symm v :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).comp_symm_deriv
      (φ.mem_isometricChartDomain.1 y.property)) _
  rw [φ.mfderiv_isometricChart_apply, isometricChart_apply, h]
  exact φ.euclideanCoord.apply_symm_apply v

/-- The coordinates of the differential of the chart invert the differential of the isometric
chart. -/
theorem coord_mfderiv_toChart_mfderiv_isometricChart (y : φ.isometricChartDomain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y) :
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.isometricChart y v)) =
      (v : EuclideanSpace ℝ _).ofLp :=
  (φ.ofLp_euclideanCoord _).symm.trans
    (congrArg WithLp.ofLp (φ.euclideanCoord_mfderiv_toChart_mfderiv_isometricChart y v))

/-- The differential of the isometric chart is injective: the differential of the chart, read in
Euclidean coordinates, is a left inverse. -/
theorem mfderiv_isometricChart_injective (y : φ.isometricChartDomain) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.isometricChart y) := fun v w h ↦ by
  rw [← φ.euclideanCoord_mfderiv_toChart_mfderiv_isometricChart y v, h,
    φ.euclideanCoord_mfderiv_toChart_mfderiv_isometricChart]

/-- The differential of the isometric chart is invertible at every point. -/
theorem isInvertible_mfderiv_isometricChart (y : φ.isometricChartDomain) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.isometricChart y).IsInvertible := by
  have := φ.finiteDimensional
  -- An injective linear map between spaces of the same finite dimension is an isomorphism.
  refine ⟨(LinearMap.linearEquivOfInjective _ (φ.mfderiv_isometricChart_injective y)
    ?_).toContinuousLinearEquiv, rfl⟩
  exact finrank_euclideanSpace_fin

/-- The differential of the isometric chart inverts that of the chart, read in Euclidean
coordinates. -/
theorem mfderiv_isometricChart_euclideanCoord_mfderiv_toChart (y : φ.isometricChartDomain)
    (u : TangentSpace 𝓘(ℝ, E) (φ.isometricChart y)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E) φ.isometricChart y
      (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u)) = u := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.toChart (φ.isometricChart y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u) = u :=
    DFunLike.congr_fun ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).symm_comp_deriv
      (φ.isometricChart_mem_source y)) u
  have he : φ.euclideanCoord.symm (φ.euclideanCoord
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u :=
    φ.euclideanCoord.symm_apply_apply _
  refine (φ.mfderiv_isometricChart_apply y _).trans ?_
  rw [he]
  exact (congrArg (fun p ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm p
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u))
    (φ.toChart_isometricChart y)).symm.trans h

variable [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)]

/-- **The isometric chart of a Euclidean Morse chart is a local Riemannian isometry.** If the
metric of `M` is the dot product of the coordinates of the Morse chart on its source, then the
inverse chart, read on the open subset of `ℝⁿ` swept out by the coordinates, preserves the inner
products of tangent vectors. -/
theorem IsEuclidean.isLocalRiemannianIsometry_isometricChart {φ : MorseChart E f x}
    (hφ : φ.IsEuclidean) :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.isometricChart where
  contMDiff := φ.contMDiff_isometricChart
  isInvertible_mfderiv := φ.isInvertible_mfderiv_isometricChart
  inner_mfderiv y v w := by
    rw [hφ.inner_eq (φ.isometricChart_mem_source y),
      Manifold.inner_tangentSpace_open_euclideanSpace]
    exact congrArg₂ (· ⬝ᵥ ·) (φ.coord_mfderiv_toChart_mfderiv_isometricChart y v)
      (φ.coord_mfderiv_toChart_mfderiv_isometricChart y w)

/-- **The isometric chart is a local Riemannian isometry exactly when the metric is Euclidean in
the Morse chart.** -/
theorem isLocalRiemannianIsometry_isometricChart_iff :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      φ.isometricChart ↔ φ.IsEuclidean := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.isLocalRiemannianIsometry_isometricChart⟩
  refine φ.isEuclidean_iff.2 fun z hz u w ↦ ?_
  obtain ⟨y, rfl⟩ : z ∈ range φ.isometricChart := φ.range_isometricChart ▸ hz
  -- Write `u` and `w` as the images of their coordinates under the differential of the
  -- isometric chart, which preserves inner products.
  have hu := φ.mfderiv_isometricChart_euclideanCoord_mfderiv_toChart y u
  have hw := φ.mfderiv_isometricChart_euclideanCoord_mfderiv_toChart y w
  calc inner ℝ u w
      = inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.isometricChart y
          (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) u)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ _) 𝓘(ℝ, E) φ.isometricChart y
          (φ.euclideanCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.isometricChart y) w))) := by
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
in `K`, whose images have pairwise disjoint closures, such that every isometric chart
`(φ c).isometricChart`, from an open subset of `ℝⁿ` onto the source of `φ c`, is a local
Riemannian isometry for this metric. In it `f` is the diagonal quadratic model
(`TauCeti.MorseChart.apply_isometricChart`). -/
theorem _root_.IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_isometricChart
    [T2Space M] [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hnd : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y),
      ∃ φ : ∀ c : ↥(criticalPoints 𝓘(ℝ, E) f ∩ K), MorseChart E f c,
        (letI : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
          ∀ c, IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            𝓘(ℝ, E) (φ c).isometricChart) ∧
          Pairwise (Disjoint on fun c ↦ closure (range (φ c).isometricChart)) := by
  obtain ⟨g, φ, hφ, hdisj⟩ := hK.exists_contMDiffRiemannianMetric_inner_eq_euclideanForm hf hnd
  let : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, φ, fun c ↦ ((φ c).isEuclidean_iff_euclideanForm.2 fun y hy v w ↦ ?_)
    |>.isLocalRiemannianIsometry_isometricChart, ?_⟩
  · rw [g.inner_eq, hφ c y hy]
  · simpa only [MorseChart.range_isometricChart] using hdisj

end TauCeti
