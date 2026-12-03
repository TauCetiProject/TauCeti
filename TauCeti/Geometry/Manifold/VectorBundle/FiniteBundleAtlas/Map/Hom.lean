/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Map
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates

/-!
# Chart readings of one-forms pulled back to an image atlas

Let `A` be a finite bundle atlas of the trivial bundle `M × F` over a manifold without boundary
modelled on a real normed space `E`, and `φ : M → N` a smooth diffeomorphism for which `A` has an
image atlas `A.map φ` (`TauCeti.FiniteBundleAtlas.map`). In chart `i` of `A` and chart `i` of
`A.map φ`, the coordinate expression of `φ` is its expression in the extended charts at the chart
centres, so its derivative is the derivative of `φ` in the tangent coordinates at the centres
(`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`). Hence the reading of
the pullback `x ↦ θ (φ x) ∘ dφ_x` of an `F`-valued one-form `θ` on `N` is the reading of `θ` at
the image point, precomposed with the derivative of the coordinate expression of `φ`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_comp_mfderiv`).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [T2Space N] (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)

/-- **Readings of a pulled-back one-form.** On the image of chart `i` of `A`, the reading of the
pullback `x ↦ θ (φ x) ∘ dφ_x` of an `F`-valued one-form `θ` on `N` is the reading of `θ` in chart
`i` of the image atlas `A.map φ`, at the image of the point under the coordinate expression of `φ`,
precomposed with the derivative of that coordinate expression. -/
theorem coord_tangentHom_comp_mfderiv
    (θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y) {i : Fin A.n} {y : E}
    (hy : y ∈ A.image i) :
    A.tangentHom.coord i (fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) y =
      ((A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).tangentHom.coord i θ
          ((A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).chart i
            (φ ((A.chart i).symm y)))).comp
        (fderiv ℝ (fun y ↦
          (A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).chart i
            (φ ((A.chart i).symm y))) y) := by
  have hx : (A.chart i).symm y ∈ A.dom i := A.symm_mem_dom hy
  have hxs : (A.chart i).symm y ∈ (A.chart i).source := A.dom_subset_chart_source i hx
  have hyt : y ∈ (A.chart i).target := by
    obtain ⟨x, hx', rfl⟩ := A.mem_image.1 hy
    exact (A.chart i).map_source (A.dom_subset_chart_source i hx')
  have hφx : φ ((A.chart i).symm y) ∈
      ((A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).chart i).source :=
    hφ i (subset_closure (mem_image_of_mem φ hx))
  -- The coordinate expression of `φ` is its expression in the extended charts at the centres,
  -- whose derivative is the derivative of `φ` in the tangent coordinates at the centres.
  have hW : (fun y ↦ (A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).chart i
      (φ ((A.chart i).symm y))) =
      writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A.center i) φ := by
    funext y
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id, chart]
    rw [map_center]
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ ((A.chart i).symm y) :=
    φ.mdifferentiable (by simp) _
  have key := MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates hφd hxs hφx
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, (A.chart i).right_inv hyt]
    at key
  rw [coord_tangentHom]
  -- `rw` cannot see through the instance arguments of the tangent bundle of `N` here.
  erw [coord_tangentHom (A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ)]
  rw [hW, key]
  simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates, id]
  rw [((A.map φ φ.continuous φ.isLocalDiffeomorph.isOpenMap φ.surjective hφ).chart i).left_inv hφx]
  ext v
  simp only [ContinuousLinearMap.comp_apply, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  -- The chart `i` of the image atlas is centred at `φ (A.center i)`, so its tangent
  -- trivialization is undone by its inverse at `φ x`, a point of the chart source.
  have hb : φ ((A.chart i).symm y) ∈
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (φ (A.center i))).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hφx
  exact congrArg (θ _) (Trivialization.symmL_continuousLinearMapAt _ hb _).symm

end FiniteBundleAtlas

end TauCeti
