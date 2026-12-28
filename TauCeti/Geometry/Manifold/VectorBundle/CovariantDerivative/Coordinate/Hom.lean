/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Chart

/-!
# The induced connection on endomorphisms of the tangent bundle in a chart

Let `∇` be a connection on the tangent bundle of a boundaryless manifold `M` and `A` an
endomorphism field of `TM` differentiable at `y`. Read in the chart at `y`, with `Γ` the Christoffel
form in the preferred trivialization at `y`, the covariant derivative of `A` for the induced
connection on `Hom(TM, TM)` is

`(∇_v A) w = dA(v) w + Γ(A w, v) - A Γ(w, v)`,

where `dA` is the derivative at the chart image of `y` of `A` written in coordinates
(`CovariantDerivative.hom_apply_apply_sub_christoffelForm`). The proof differentiates the vector
field `W` with constant coordinates `w` and its image `A W`, whose coordinates are those of `A`
applied to `w`: `∇_v W = Γ(w, v)`, and `∇_v (A W)` is `dA(v) w + Γ(A w, v)`.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (minSmoothness 𝕜 2) M]
  [I.Boundaryless]

/-- **The covariant derivative of an endomorphism field in a chart.** For a connection `∇` on the
tangent bundle and an endomorphism field `A` differentiable at `y`,
`(∇_v A) w - (Γ(A w, v) - A Γ(w, v)) = dA(v) w`, where `Γ` is the Christoffel form in the
preferred trivialization at `y` and `dA` the derivative of `A` written in the chart at `y`. -/
theorem hom_apply_apply_sub_christoffelForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {A : ∀ y : M, TangentSpace I y →L[𝕜] TangentSpace I y} {y : M}
    (hA : MDiffAt (fun z ↦ TotalSpace.mk' (E →L[𝕜] E)
      (E := fun z : M ↦ TangentSpace I z →L[𝕜] TangentSpace I z) z (A z)) y)
    (v w : TangentSpace I y) :
    cov.hom cov A y v w -
        (christoffelForm (Module.finBasis 𝕜 E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) y).baseSet)) y (A y w) v -
        A y (christoffelForm (Module.finBasis 𝕜 E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) y).baseSet)) y w v)) =
      fderiv 𝕜 (fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) y
        ((extChartAt I y).symm z) y ((extChartAt I y).symm z) (A ((extChartAt I y).symm z)))
        (extChartAt I y y) v w := by
  -- `TangentSpace I y` is `E` only after unfolding a definition, so the rewrites below with lemmas
  -- about model-space vectors need `v` and `w` bound with type `E`.
  revert v w
  intro (v : E) (w : E)
  let a : E → E →L[𝕜] E := fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) y ((extChartAt I y).symm z) y ((extChartAt I y).symm z)
      (A ((extChartAt I y).symm z))
  have ha : DifferentiableAt 𝕜 a (extChartAt I y y) :=
    ((mdifferentiableAt_hom_bundle _).1 hA).2.differentiableAt_comp_extChartAt_symm
  -- `W` is the vector field with constant coordinates `w` in the trivialization at `y`.
  let W : ∀ z : M, TangentSpace I z := FiberBundle.extend E (E := TangentSpace I) (x := y) w
  have hW : MDiffAt (T% W) y := FiberBundle.mdifferentiableAt_extend I E _
  have hWy : W y = w := FiberBundle.extend_apply_self (x := y) E _
  -- Near the chart image of `y`, the coordinates of `A W` are `a z w`.
  have hAW : sectionCoord 𝕜 (F := E) id (fun z ↦ A z (W z)) y ∘ (extChartAt I y).symm
      =ᶠ[𝓝 (extChartAt I y y)] fun z ↦ a z w := by
    filter_upwards [extChartAt_target_mem_nhds y] with z hz
    have hz' := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
    simp only [Function.comp_apply, sectionCoord_apply, id_eq, W, a,
      extend_eq_trivializationAt_symm (I := I) (x := y) w, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hz']
  have h1 : cov W y v = christoffelForm (Module.finBasis 𝕜 E) (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) y).baseSet)) y w v := by
    rw [covariantDerivative_extend_eq_christoffelMap (x := y) (Module.finBasis 𝕜 E) v w,
      christoffelMap_apply, symmL_trivializationAt_self, symmL_trivializationAt_self,
      continuousLinearMapAt_trivializationAt_self]
  have h2 := cov.alongMap_apply_sub_christoffelForm (J := I) id (fun z ↦ A z (W z)) y v
  rw [cov.alongMap_id (hA.clm_bundle_apply hW), mfderiv_id] at h2
  simp only [id_eq] at h2
  rw [hAW.fderiv_eq, fderiv_clm_apply ha (differentiableAt_const w), fderiv_fun_const, hWy] at h2
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h2
  have hhom := hom_apply cov cov hA hW v
  rw [hWy] at hhom
  -- `∇_v A w = ∇_v (A W) - A (∇_v W)`, and the two Christoffel terms `A Γ(w, v)` cancel.
  rw [hhom, h1, sub_sub_sub_cancel_right]
  exact h2

end CovariantDerivative
