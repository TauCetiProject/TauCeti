/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.ModelWithCorners.ModelHomeomorph
public import TauCeti.Geometry.Manifold.Orientation.Atlas
import TauCeti.Geometry.Manifold.Orientation.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.LinearAlgebra.Reflection

/-!
# Oriented atlases on half-spaces and quadrants

On a manifold modelled on the Euclidean half-space or quadrant of dimension at least two,
the charts carrying a given manifold orientation to a fixed model orientation form an
oriented atlas of the original regularity. The atlas recovers the given orientation by
`TauCeti.IsOrientedAtlas.orientation_setOf_isOrientationPreservingAt`.

The local argument for boundaryless manifolds in `TauCeti.Geometry.Manifold.Orientation.Atlas`
uses reflections centred at interior points. At a corner an arbitrary reflection can leave
the model range. Here a single linear symmetry of negative determinant works throughout
the model. Reflect a tangential coordinate in the half-space and interchange two coordinates
in the quadrant.

The dimension restriction matters. Every half-line chart preserves the inward direction at
a boundary point. Thus an oriented atlas would give the same sign in the preferred charts
at both endpoints of an interval, which `TauCeti.not_isOrientedAtlas_Icc` rules out.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition, Proposition 15.6, for the
  oriented-atlas criterion without boundary.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

open Manifold.Orientation

variable {M : Type*} [TopologicalSpace M] {ι : Type*} [Fintype ι]

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A linear symmetry of the model range reverses the constant model orientation at a given
point exactly when its determinant is negative. This holds also at the boundary. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isOrientationReversingAt_modelHomeomorph_iff
    (R : E ≃L[ℝ] E) (hR : R '' range I = range I)
    (μ : Orientation ℝ E ι) (hι : Fintype.card ι = Module.finrank ℝ E) (z : H) :
    IsOrientationReversingAt (model (I := I) μ hι) (model (I := I) μ hι)
      (R.modelHomeomorph hR) z ↔ LinearMap.det (R : E →ₗ[ℝ] E) < 0 := by
  rw [isOrientationReversingAt_iff_of_coe_eq _ _ _ _ R (R.mfderiv_modelHomeomorph hR z).symm,
    orientationAt_model, orientationAt_model]
  exact Orientation.map_eq_neg_iff_det_neg μ R.toLinearEquiv hι

variable [ChartedSpace H M] [IsManifold I 1 M] (n : ℕ∞ω) [NeZero n] [IsManifold I n M]

/-- If the model range has a linear symmetry of negative determinant, the positive charts
for any orientation form an oriented atlas, even on a manifold with corners. -/
theorem isOrientedAtlas_setOf_isOrientationPreservingAt_of_det_neg
    (o : Manifold.Orientation I M ι) (μ : Orientation ℝ E ι)
    {R : E ≃L[ℝ] E} (hR : R '' range I = range I)
    (hdet : LinearMap.det (R : E →ₗ[ℝ] E) < 0) :
    IsOrientedAtlas I n {e | e ∈ IsManifold.maximalAtlas I n M ∧
      ∀ x ∈ e.source, IsOrientationPreservingAt o (model (I := I) μ o.card_eq) e x} := by
  apply (isOrientedAtlas_setOf_isOrientationPreservingAt_iff o μ).mpr
  intro x
  let c := chartAt H x
  have hc : c ∈ IsManifold.maximalAtlas I n M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source H x
  rcases (c.isLocalDiffeomorphAt_of_mem_maximalAtlas hc hx
    ).isOrientationPreservingAt_or_isOrientationReversingAt (NeZero.ne n) o
      (model (I := I) μ o.card_eq) with hp | hr
  · exact ⟨c, hc, hx, hp⟩
  · -- Transport along the identity on M to postcompose only the chart.
    refine ⟨_, R.transHomeomorph_modelHomeomorph_mem_maximalAtlas hR
      (Diffeomorph.refl I M n) le_rfl hc, hx, ?_⟩
    have hrev := (R.isOrientationReversingAt_modelHomeomorph_iff hR μ o.card_eq (c x)).2 hdet
    exact hrev.comp hr

omit [IsManifold I n M] in
private theorem orientable_iff_exists_atlas_of_positive_charts
    (h : ∀ (o : Manifold.Orientation I M (Fin (Module.finrank ℝ E)))
      (μ : Orientation ℝ E (Fin (Module.finrank ℝ E))),
      IsOrientedAtlas I n {e | e ∈ IsManifold.maximalAtlas I n M ∧
        ∀ x ∈ e.source, IsOrientationPreservingAt o (model (I := I) μ o.card_eq) e x}) :
    Orientable I M ↔ ∃ A : Set (OpenPartialHomeomorph M H), IsOrientedAtlas I n A := by
  refine ⟨fun ⟨⟨o⟩⟩ ↦ ?_, fun ⟨_, hA⟩ ↦ hA.orientable⟩
  exact ⟨_, h o (Module.finBasis ℝ E).orientation⟩

end Model

section HalfSpace

variable {d : ℕ} [NeZero d] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) 1 M] (n : ℕ∞ω) [NeZero n] [IsManifold (𝓡∂ d) n M]

/-- On a half-space manifold of dimension at least two the charts carrying `o` to `μ`
form an oriented atlas, with no restriction on the boundary of the manifold. -/
theorem isOrientedAtlas_setOf_isOrientationPreservingAt_halfSpace
    (o : Manifold.Orientation (𝓡∂ d) M ι) (μ : Orientation ℝ (EuclideanSpace ℝ (Fin d)) ι)
    (hd : 1 < d) :
    IsOrientedAtlas (𝓡∂ d) n {e | e ∈ IsManifold.maximalAtlas (𝓡∂ d) n M ∧
      ∀ x ∈ e.source, IsOrientationPreservingAt o (model (I := 𝓡∂ d) μ o.card_eq) e x} := by
  let i : Fin d := ⟨1, hd⟩
  have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
  let v := EuclideanSpace.single (𝕜 := ℝ) i 2
  have h : EuclideanSpace.projₗ i v = 2 := by simp [v]
  refine isOrientedAtlas_setOf_isOrientationPreservingAt_of_det_neg n o μ
    (R := (Module.reflection h).toContinuousLinearEquiv) ?_ ?_
  · rw [range_modelWithCornersEuclideanHalfSpace]
    refine (Module.bijOn_reflection_of_mapsTo h ?_).image_eq
    intro y hy
    simpa [Module.reflection_apply, v, hi.symm] using hy
  · simp [← LinearEquiv.coe_det]

variable (M) in
/-- A manifold on a half-space of dimension at least two is orientable exactly when
it admits an oriented atlas of the same regularity. -/
theorem orientable_iff_exists_atlas_halfSpace (hd : 1 < d) :
    Orientable (𝓡∂ d) M ↔ ∃ A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace d)),
      IsOrientedAtlas (𝓡∂ d) n A :=
  orientable_iff_exists_atlas_of_positive_charts n fun o μ ↦
    isOrientedAtlas_setOf_isOrientationPreservingAt_halfSpace n o μ hd

end HalfSpace

section Quadrant

variable {d : ℕ} [ChartedSpace (EuclideanQuadrant d) M]
  [IsManifold (𝓡c d) 1 M] (n : ℕ∞ω) [NeZero n] [IsManifold (𝓡c d) n M]

/-- On a quadrant manifold of dimension at least two the charts carrying `o` to `μ`
form an oriented atlas at all depths. -/
theorem isOrientedAtlas_setOf_isOrientationPreservingAt_quadrant
    (o : Manifold.Orientation (𝓡c d) M ι) (μ : Orientation ℝ (EuclideanSpace ℝ (Fin d)) ι)
    (hd : 1 < d) :
    IsOrientedAtlas (𝓡c d) n {e | e ∈ IsManifold.maximalAtlas (𝓡c d) n M ∧
      ∀ x ∈ e.source, IsOrientationPreservingAt o (model (I := 𝓡c d) μ o.card_eq) e x} := by
  -- Interchanging coordinates i and j is reflection in the hyperplane y i = y j.
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let v := EuclideanSpace.single (𝕜 := ℝ) i 1 - EuclideanSpace.single j 1
  let f : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.projₗ i - EuclideanSpace.projₗ j
  have h : f v = 2 := by
    norm_num [f, v, hij, hij.symm]
  refine isOrientedAtlas_setOf_isOrientationPreservingAt_of_det_neg n o μ
    (R := (Module.reflection h).toContinuousLinearEquiv) ?_ ?_
  · rw [range_modelWithCornersEuclideanQuadrant]
    refine (Module.bijOn_reflection_of_mapsTo h ?_).image_eq
    intro y hy k
    by_cases hki : k = i
    · subst k
      simpa [Module.reflection_apply, f, v, hij, hij.symm] using hy j
    by_cases hkj : k = j
    · subst k
      simpa [Module.reflection_apply, f, v, hij, hij.symm] using hy i
    · simpa [Module.reflection_apply, v, hki, hkj] using hy k
  · simp [← LinearEquiv.coe_det]

variable (M) in
/-- A manifold on a quadrant of dimension at least two is orientable exactly when
it admits an oriented atlas of the same regularity. -/
theorem orientable_iff_exists_atlas_quadrant (hd : 1 < d) :
    Orientable (𝓡c d) M ↔ ∃ A : Set (OpenPartialHomeomorph M (EuclideanQuadrant d)),
      IsOrientedAtlas (𝓡c d) n A :=
  orientable_iff_exists_atlas_of_positive_charts n fun o μ ↦
    isOrientedAtlas_setOf_isOrientationPreservingAt_quadrant n o μ hd

end Quadrant

section HalfLine

open Fact.Manifold

variable {n : ℕ∞ω} [NeZero n]

/-- At a boundary point of a one-dimensional manifold every half-line chart takes inward
vectors to inward vectors. Thus the orientation of an oriented atlas, read in the preferred
chart at that point, must equal the model orientation, even if the preferred chart is not
in the atlas. -/
theorem IsOrientedAtlas.orientationAt_orientation_of_mem_boundary
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) 1 M]
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 1))}
    (hA : IsOrientedAtlas (𝓡∂ 1) n A) (μ : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) ι)
    (hι : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) :
    (hA.orientation μ hι).orientationAt x = μ := by
  obtain ⟨e, he, hxe⟩ := hA.exists_mem_source x
  obtain ⟨L, hL, hmap⟩ := hA.orientation_spec μ hι he hxe
  have he₁ : e ∈ IsManifold.maximalAtlas (𝓡∂ 1) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n))
      (hA.subset_maximalAtlas he)
  have hd := e.isLocalDiffeomorphAt_of_mem_maximalAtlas he₁ hxe
  let v : TangentSpace (𝓡∂ 1) x := EuclideanSpace.single 0 1
  have hout : IsOutwardPointing (e x) (-(mfderiv (𝓡∂ 1) (𝓡∂ 1) e x v)) := by
    rw [← map_neg]
    exact (hd.isOutwardPointing_mfderiv_iff one_ne_zero _).mpr
      (isOutwardPointing_neg_single_zero hx)
  have hpos := (isOutwardPointing_neg_iff_proj ((hd.isBoundaryPoint_iff one_ne_zero).mp hx)).mp
    hout
  -- Read the source tangent space in the preferred chart, so L has a one-by-one matrix.
  let D : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := L
  have hdet : 0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
      Matrix.det_fin_one, LinearMap.toMatrix_apply]
    rw [← hL] at hpos
    simpa [EuclideanSpace.basisFun_apply] using! hpos
  exact (Orientation.map ι D.toLinearEquiv).injective
    (hmap.trans ((Orientation.map_eq_iff_det_pos μ D.toLinearEquiv hι).2 hdet).symm)

/-- A nondegenerate closed interval admits no oriented atlas on the half-line model.
Its increasing orientation has opposite signs at the endpoints, as does its negative. -/
@[simp]
theorem not_isOrientedAtlas_Icc {a b : ℝ} [hab : Fact (a < b)]
    (A : Set (OpenPartialHomeomorph (Icc a b) (EuclideanHalfSpace 1))) :
    ¬ IsOrientedAtlas (𝓡∂ 1) n A := by
  intro hA
  let μ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation
  have hι : Fintype.card (Fin 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  have hl := hA.orientationAt_orientation_of_mem_boundary μ hι (x := ⊥) Icc_isBoundaryPoint_bot
  have hr := hA.orientationAt_orientation_of_mem_boundary μ hι (x := ⊤) Icc_isBoundaryPoint_top
  rcases (hA.orientation μ hι).eq_or_eq_neg (Manifold.Orientation.interval a b) with h | h
  · rw [h, orientationAt_interval] at hr
    simp only [Icc.coe_top, lt_self_iff_false, ↓reduceIte] at hr
    exact Module.Ray.ne_neg_self μ hr.symm
  · rw [h, orientationAt_neg, orientationAt_interval] at hl
    simp only [Icc.coe_bot, hab.out, ↓reduceIte] at hl
    exact Module.Ray.ne_neg_self μ hl.symm

end HalfLine

end TauCeti
