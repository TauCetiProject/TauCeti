/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.Image
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Pullback of differential forms along a family of linear maps

Let `f : M → N` be a map between manifolds and `Df x : T_xM →L[ℝ] T_{f x}N` a family of continuous
linear maps along `f`. It need not be the differential of `f`: the case of interest is a weak
differential of a Sobolev map. The pullback of a rough form `ω` on `N` is the rough form
`TauCeti.RoughForm.pullbackAlong f Df ω` on `M` with value
`(v₁, …, v_k) ↦ ω (f x) (Df x v₁, …, Df x v_k)` at `x`. For `Df = mfderiv f` it is
`TauCeti.mpullback` (`TauCeti.RoughForm.pullbackAlong_mfderiv`).

This file contains the pointwise algebra, which needs no regularity of `f`, `Df` or `ω`: the value
in degree zero, compatibility with wedge products for a bilinear coefficient pairing and with
linear maps of the coefficients, the two composition laws, and the chart expression
(`TauCeti.RoughForm.inChartAt_pullbackAlong`).
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

namespace RoughForm

variable {E H M E' H' N E'' H'' P F F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]
  {f : M → N} {k l : ℕ}

section Algebra

variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul ℝ F]

/-- The pullback of a rough form `ω` on `N` along a family `Df x : T_xM →L[ℝ] T_{f x}N` of linear
maps along `f : M → N`, as a linear map in `ω`: at `x` it is
`(v₁, …, v_k) ↦ ω (f x) (Df x v₁, …, Df x v_k)`. -/
def pullbackAlong (f : M → N) (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) :
    RoughForm J N F k →ₗ[ℝ] RoughForm I M F k where
  toFun ω x := (ω (f x)).compContinuousLinearMap (Df x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- The value of `TauCeti.RoughForm.pullbackAlong` at a point. -/
theorem pullbackAlong_eq_compContinuousLinearMap (ω : RoughForm J N F k) (x : M) :
    pullbackAlong f Df ω x = (ω (f x)).compContinuousLinearMap (Df x) := by rfl

/-- Evaluation of the pullback along `Df` on tangent vectors. -/
@[simp]
theorem pullbackAlong_apply (ω : RoughForm J N F k) (x : M) (v : Fin k → TangentSpace I x) :
    pullbackAlong f Df ω x v = ω (f x) fun i ↦ Df x (v i) := by rfl

/-- The pullback at `x` depends on the family only through `Df x`. -/
theorem pullbackAlong_congr {x : M} (h : Df x = Df' x) (ω : RoughForm J N F k) :
    pullbackAlong f Df ω x = pullbackAlong f Df' ω x := by
  simp only [pullbackAlong_eq_compContinuousLinearMap, h]

/-- The pullback along the differential of `f` is the pullback along `f`. -/
@[simp]
theorem pullbackAlong_mfderiv (ω : RoughForm J N F k) :
    pullbackAlong f (fun x ↦ mfderiv I J f x) ω = mpullback I J f ω := by
  ext x v
  simp

/-- In degree zero the pullback of a function is the composite with `f`, for every family `Df`. -/
@[simp]
theorem pullbackAlong_ofFunction (a : N → F) :
    pullbackAlong f Df (ofFunction J a) = ofFunction I (a ∘ f) := by
  ext x v
  simp

/-- The pullback of a form of positive degree along the zero family vanishes. -/
@[simp]
theorem pullbackAlong_zero_family (hk : k ≠ 0) (ω : RoughForm J N F k) :
    pullbackAlong f (fun _ : M ↦ (0 : TangentSpace I _ →L[ℝ] TangentSpace J _)) ω = 0 := by
  ext x v
  exact (ω (f x)).map_coord_zero ⟨0, Nat.pos_of_ne_zero hk⟩ (by simp)

/-- **Postcomposition.** The pullback along `g ∘ f`, for the family `x ↦ dg_{f x} ∘ Df x`, is the
pullback along `f` of the pullback along `g`. -/
theorem pullbackAlong_mfderiv_comp (g : N → P) (ω : RoughForm K P F k) :
    pullbackAlong (g ∘ f) (fun x ↦ (mfderiv J K g (f x)).comp (Df x)) ω =
      pullbackAlong f Df (mpullback J K g ω) := by
  ext x v
  simp

/-- **Precomposition.** The pullback along `f ∘ θ`, for the family `x ↦ Df (θ x) ∘ dθ_x`, is the
pullback along `θ` of the pullback along `f`. -/
theorem pullbackAlong_comp_mfderiv (θ : P → M) (ω : RoughForm J N F k) :
    pullbackAlong (f ∘ θ) (fun x ↦ (Df (θ x)).comp (mfderiv K I θ x)) ω =
      mpullback K I θ (pullbackAlong f Df ω) := by
  ext x v
  simp

end Algebra

section Coefficients

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- Pullback along `Df` commutes with continuous linear maps of the coefficients. -/
@[simp]
theorem pullbackAlong_mapCoeff (L : F₁ →L[ℝ] F₂) (ω : RoughForm J N F₁ k) :
    pullbackAlong f Df (mapCoeff L ω) = mapCoeff L (pullbackAlong f Df ω) := by
  ext x v
  simp

/-- Pullback along `Df` commutes with the wedge product for a bounded bilinear pairing of the
coefficients. -/
@[simp]
theorem pullbackAlong_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (ω : RoughForm J N F₁ k)
    (η : RoughForm J N F₂ l) :
    pullbackAlong f Df (ω.wedgeWith μ η) =
      (pullbackAlong f Df ω).wedgeWith μ (pullbackAlong f Df η) := by
  ext x v
  simp only [pullbackAlong_apply, wedgeWith_apply]

/-- **The chart expression.** In the preferred charts at `x₀` and `y₀`, the coordinate expression of
the pullback along `Df` is that of `ω`, read at the image point, precomposed with the coordinate
expression of `Df`. -/
theorem inChartAt_pullbackAlong [IsManifold J 1 N] (ω : RoughForm J N F k) {x₀ : M} {y₀ : N} {y : E}
    (hy : y ∈ chartPreimageDomain I J x₀ y₀ f) :
    (pullbackAlong f Df ω).inChartAt x₀ y =
      (ω.inChartAt y₀ (extChartAt J y₀ (f ((extChartAt I x₀).symm y)))).compContinuousLinearMap
        (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y) := by
  set z := f ((extChartAt I x₀).symm y)
  have hz : z ∈ (chartAt H' y₀).source :=
    (symm_mem_chartAt_source_of_mem_chartPreimageDomain hy).2
  -- The two derivatives of the chart of `N` cancel.
  have hcancel (w : TangentSpace J z) :
      mfderivWithin 𝓘(ℝ, E') J (extChartAt J y₀).symm (range J) (extChartAt J y₀ z)
        (mvfderiv J (extChartAt J y₀) z w) = w :=
    DFunLike.congr_fun (mfderivWithin_extend_symm_comp_mfderiv_extend'
      (IsManifold.chart_mem_maximalAtlas y₀) hz) w
  have hleft : z = (extChartAt J y₀).symm (extChartAt J y₀ z) :=
    ((extChartAt J y₀).left_inv (by rwa [extChartAt_source])).symm
  ext v
  rw [inChartAt_apply, pullbackAlong_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    inChartAt_apply]
  refine (apply_tangentSpaceCast hleft _).symm.trans (congrArg _ (funext fun i ↦ ?_))
  -- `tangentSpaceCast` is the identity of the model space, and the arguments are the same vectors
  -- after the cancellation.
  rw [Function.comp_apply, chartTangentHom_apply]
  exact (hcancel _).symm

end Coefficients

end RoughForm

end TauCeti
