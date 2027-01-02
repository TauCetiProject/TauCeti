/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Differentiating a map into the total space of a fibre bundle

A map `f` from a manifold into the total space of a fibre bundle is read, near a point `x`, in the
chart of the total space centred at `f x`.  By `FiberBundle.extChartAt` that chart is the
trivialization at the base point `(f x).proj` followed by the base chart there, so the reading of
`f` is the pair of its base map read in the base chart and of its fibre coordinate read in that
trivialization.  This file turns that observation into a criterion: `f` has the manifold
derivative `L` within a set exactly when its base map has the manifold derivative `L` followed by
the first projection and its fibre coordinate has the derivative `L` followed by the second
projection.  This is the derivative form of `mdifferentiableWithinAt_totalSpace_iff`.

For a curve `z` the criterion is restated with ordinary derivatives: the curve has a manifold
derivative within a parameter set exactly when it is continuous there and its base curve read in
the base chart and its fibre coordinate have derivatives.  This is the form in which a curve into a
vector bundle is compared with a pair of ordinary derivatives, and in particular the form in which
an integral curve of a vector field on a tangent bundle is unpacked into an equation on its base
curve and one on its velocity.

## Main results

* `TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_iff`: the manifold derivative of a map into a
  total space, within a set, read through its two components: the manifold derivative of its base
  map and the derivative of its fibre coordinate in the trivialization at the base point of the
  image.
* `TauCeti.Manifold.hasMFDerivAt_totalSpace_iff`: its unrestricted case.
* `TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_curve_iff`: the case of a curve, read as the
  pair of the derivative of its base curve in the base chart and of the derivative of its fibre
  coordinate in the trivialization, both taken at the current point of the curve.
* `TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff`: its unrestricted case.
* `TauCeti.Manifold.fst_mfderiv_apply_of_proj_eq`: a map `Φ` from the total space to `B × N`
  covering the identity of `B` keeps the components of tangent vectors along `B`.
* `TauCeti.Manifold.extChartAt_totalSpace_apply_snd`: the fibre coordinate of a point in a chart
  of the total space is its fibre coordinate in the trivialization at the centre of the chart.
* `TauCeti.Manifold.mvfderiv_extChartAt_proj_apply`: the derivative of the base point read in a
  chart of the base is the tangent coordinate change applied to the base component.
* `Bundle.TotalSpace.hasMFDerivAt_smul_curve`: in a vector bundle, the velocity of a scalar
  curve `r ↦ f r • z` through the fibre of `z`.
* `TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul`: in a vector bundle, the velocity of a
  straight line `r ↦ a + r • b` in the fibre over `x`.
* `TauCeti.Manifold.mfderiv_totalSpaceMk_add_smul_apply_one`: the same velocity, as the value of
  `mfderiv` at `1`.
* `TauCeti.Manifold.mfderiv_totalSpaceMk`: the derivative of a section is the pair of the identity
  and the derivative of its fibre coordinate; `TauCeti.Manifold.range_mfderiv_totalSpaceMk`: its
  range is the graph of the latter.
* `TauCeti.Manifold.apply_mk_eq_apply_zeroSection_of_mvfderiv_eq_zero`: over `ℝ` or `ℂ`, a
  function on a vector bundle that is differentiable at the points of one fibre, with vanishing
  derivative on vertical vectors there, is constant on that fibre.
* `TauCeti.Manifold.apply_eq_apply_zeroSection_of_mvfderiv_eq_zero`: over `ℝ` or `ℂ`, a
  differentiable function on a vector bundle whose derivative vanishes on vertical vectors is
  constant on each fibre, equal there to its value on the zero section.

-/

public section

open Bundle Filter Set
open scoped Manifold Topology

noncomputable section

variable
  {𝕜 B F : Type*} {V : B → Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F V]
  {z : 𝕜 → TotalSpace F V} {s : Set 𝕜} {t : 𝕜} {a : EB} {b : F}

namespace TauCeti.Manifold

/-- The fibre coordinate of a point `y` in the chart of the total space at `x` is its fibre
coordinate in the trivialization at `x.proj`: by `FiberBundle.extChartAt` that chart is the
trivialization followed by a chart of the base, which leaves the fibre coordinate unchanged. -/
theorem extChartAt_totalSpace_apply_snd (x y : TotalSpace F V) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) x y).2 = (trivializationAt F V x.proj y).2 := by
  rw [FiberBundle.extChartAt]
  -- The second factor of `(extChartAt IB x.proj).prod (PartialEquiv.refl F)` is the identity.
  rfl

/-- The derivative of the base point of `z`, read in the chart of the base at `b₀`, at a point `x`
of the total space over the chart domain at `b₀`, is the tangent coordinate change from the chart
at `x.proj` to the chart at `b₀` applied to the base component of the tangent vector. -/
theorem mvfderiv_extChartAt_proj_apply [IsManifold IB 1 B] {b₀ : B} {x : TotalSpace F V}
    (hx : x.proj ∈ (chartAt HB b₀).source) (v : TangentSpace (IB.prod 𝓘(𝕜, F)) x) :
    mvfderiv (IB.prod 𝓘(𝕜, F)) (fun z ↦ extChartAt IB b₀ z.proj) x v =
      tangentCoordChange IB x.proj b₀ x.proj v.1 := by
  refine (mvfderiv_comp_apply (g := extChartAt IB b₀) (f := π F V) x
    (mdifferentiableAt_extChartAt hx) (mdifferentiableAt_proj V) v).trans ?_
  rw [Bundle.mfderiv_proj_apply]
  refine (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans ?_
  rw [(hasMFDerivAt_extChartAt hx).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hx]
  -- The two sides differ only by the identification of the tangent space of `EB` with `EB`, which
  -- is the identity, and in the type ascription of `v.1`, in `TangentSpace IB x.proj` on the left
  -- and in the model `EB` on the right, which are the same type by definition.
  rfl

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] {f : M → TotalSpace F V} {u : Set M} {x : M}
  {L : TangentSpace IM x →L[𝕜] TangentSpace (IB.prod 𝓘(𝕜, F)) (f x)}

/-- **The manifold derivative of a map into a total space.**  A map `f` into the total space of a
fibre bundle has the manifold derivative `L` within `u` at `x` exactly when its base map has the
manifold derivative `L` followed by the first projection there and its fibre coordinate, read in
the trivialization at `(f x).proj`, has the derivative `L` followed by the second projection.
This is the derivative form of `mdifferentiableWithinAt_totalSpace_iff`. -/
theorem hasMFDerivWithinAt_totalSpace_iff :
    HasMFDerivWithinAt IM (IB.prod 𝓘(𝕜, F)) f u x L ↔
      HasMFDerivWithinAt IM IB (fun y ↦ (f y).proj) u x
          ((ContinuousLinearMap.fst 𝕜 (TangentSpace IB (f x).proj) F).comp L) ∧
        HasMFDerivWithinAt IM 𝓘(𝕜, F) (fun y ↦ (trivializationAt F V (f x).proj (f y)).2) u x
          ((ContinuousLinearMap.snd 𝕜 (TangentSpace IB (f x).proj) F).comp L) := by
  set e := trivializationAt F V (f x).proj
  unfold HasMFDerivWithinAt
  rw [and_and_and_comm, ← FiberBundle.continuousWithinAt_totalSpace, and_congr_right_iff]
  intro hf
  -- Read in charts, `f` is the pair of its base map read in the base chart and of its fibre
  -- coordinate, at every point whose base point lies in the base set of `e`.
  have hpt : ∀ v, ((f ((extChartAt IM x).symm v)).proj ∈ e.baseSet) →
      writtenInExtChartAt IM (IB.prod 𝓘(𝕜, F)) x f v =
        (writtenInExtChartAt IM IB x (fun y ↦ (f y).proj) v,
          writtenInExtChartAt IM 𝓘(𝕜, F) x (fun y ↦ (e (f y)).2) v) := by
    intro v hv
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    exact Bundle.extChartAt_apply_of_mem_baseSet (f x) hv
  have hmem : (fun y ↦ (f y).proj) ⁻¹' e.baseSet ∈ 𝓝[u] x :=
    ((FiberBundle.continuous_proj F V).continuousWithinAt.comp hf (mapsTo_image f u))
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V _))
  -- Pulled back to the chart of `M`, the identification `hpt` holds near the centre.
  have hfun := Filter.eventually_of_mem (extChartAt_preimage_mem_nhdsWithin hmem) hpt
  have hx := hpt _ (by
    rw [extChartAt_to_inv]; exact FiberBundle.mem_baseSet_trivializationAt F V _)
  refine (Filter.EventuallyEq.hasFDerivWithinAt_iff hfun hx).trans ?_
  -- `tangentSpaceCastModel` is the identity of the model spaces, so the derivative of the pair is
  -- the pair of the derivatives of its components, as in `HasMFDerivWithinAt.prodMk`.
  refine ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun h ↦ (h.1.prodMk h.2).congr_fderiv ?_⟩
  -- A continuous linear map into a product is the pair of its two components.
  ext v <;> rfl

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_iff`. -/
theorem hasMFDerivAt_totalSpace_iff :
    HasMFDerivAt IM (IB.prod 𝓘(𝕜, F)) f x L ↔
      HasMFDerivAt IM IB (fun y ↦ (f y).proj) x
          ((ContinuousLinearMap.fst 𝕜 (TangentSpace IB (f x).proj) F).comp L) ∧
        HasMFDerivAt IM 𝓘(𝕜, F) (fun y ↦ (trivializationAt F V (f x).proj (f y)).2) x
          ((ContinuousLinearMap.snd 𝕜 (TangentSpace IB (f x).proj) F).comp L) :=
  hasMFDerivWithinAt_univ.symm.trans <| hasMFDerivWithinAt_totalSpace_iff.trans <|
    and_congr hasMFDerivWithinAt_univ hasMFDerivWithinAt_univ

end General

section OverBase

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]

/-- A map `Φ` from the total space to `B × N` which is differentiable at `w` and covers the identity
of `B` near `w` keeps the components of tangent vectors along `B`: `(dΦ_w ζ).1 = ζ.1`. -/
theorem fst_mfderiv_apply_of_proj_eq {Φ : TotalSpace F V → B × N} {w : TotalSpace F V}
    (hΦ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod IN) Φ w)
    (hproj : ∀ᶠ z in 𝓝 w, (Φ z).1 = z.proj) (ζ : TangentSpace (IB.prod 𝓘(𝕜, F)) w) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) (IB.prod IN) Φ w ζ : EB × EN).1 = (ζ : EB × F).1 := by
  have h := TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp (Φ := Prod.fst) (Ψ := Φ)
    (κ := TotalSpace.proj) hproj mdifferentiableAt_fst hΦ ζ
  rw [mfderiv_fst, Bundle.mfderiv_proj_apply] at h
  -- `ContinuousLinearMap.fst` on the tangent space of `B × N` is the first component in the model
  -- product `EB × EN`, which is that tangent space by definition.
  exact h

end OverBase

/-- **The manifold derivative of a curve into a total space.**  A curve into the total space of a
fibre bundle has the manifold derivative determined by `(a, b)` within the parameter set `s` at
`t` exactly when it is continuous there, its base curve read in the base chart at the current base
point has derivative `a`, and its fibre coordinate read in the trivialization at that point has
derivative `b`.  This is the case of `TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_iff` for a
curve. -/
theorem hasMFDerivWithinAt_totalSpace_curve_iff :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      ContinuousWithinAt z s t ∧
        HasDerivWithinAt (fun r ↦ extChartAt IB (z t).proj (z r).proj) a s t ∧
          HasDerivWithinAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b s t := by
  -- The components of the derivative of the curve are the derivatives determined by `a` and `b`.
  have h₁ : (ContinuousLinearMap.fst 𝕜 EB F).comp ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) =
      (1 : 𝕜 →L[𝕜] 𝕜).smulRight a := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, ContinuousLinearMap.coe_fst',
      ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  have h₂ : (ContinuousLinearMap.snd 𝕜 EB F).comp ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) =
      (1 : 𝕜 →L[𝕜] 𝕜).smulRight b := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.comp_toSpanSingleton, ContinuousLinearMap.coe_snd',
      ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  -- `rw [h₁, h₂]` fails here: in the goal the derivatives are typed through the tangent spaces.
  refine hasMFDerivWithinAt_totalSpace_iff.trans <| (and_congr
    ⟨fun h ↦ h.congr_mfderiv h₁, fun h ↦ h.congr_mfderiv h₁.symm⟩
    ⟨fun h ↦ h.congr_mfderiv h₂, fun h ↦ h.congr_mfderiv h₂.symm⟩).trans ?_
  -- The fibre coordinate has values in the model fibre, where the two derivatives agree.
  have hfib : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F)
      (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight b) ↔
        HasDerivWithinAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b s t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
      ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt
  refine (and_congr hasMFDerivWithinAt_curve_iff hfib).trans ?_
  rw [FiberBundle.continuousWithinAt_totalSpace]
  -- The continuity of the fibre coordinate follows from its derivative.
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨⟨h₁, h₃.continuousWithinAt⟩, h₂, h₃⟩,
    fun ⟨⟨h₁, _⟩, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_totalSpace_curve_iff`. -/
theorem hasMFDerivAt_totalSpace_curve_iff :
    HasMFDerivAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      ContinuousAt z t ∧
        HasDerivAt (fun r ↦ extChartAt IB (z t).proj (z r).proj) a t ∧
          HasDerivAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b t := by
  refine hasMFDerivWithinAt_univ.symm.trans ?_
  rw [hasMFDerivWithinAt_totalSpace_curve_iff, continuousWithinAt_univ, hasDerivWithinAt_univ,
    hasDerivWithinAt_univ]

end TauCeti.Manifold

namespace Bundle.TotalSpace

section VectorBundle

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The fibre coordinate of `c • y` is `c` times that of `y`, by linearity of the trivialization
at the base point of `y`. -/
theorem trivializationAt_smul_snd (y : TotalSpace F V) (c : 𝕜) :
    (trivializationAt F V y.proj (⟨y.proj, c • y.snd⟩ : TotalSpace F V)).2 =
      c • (trivializationAt F V y.proj y).2 :=
  ((trivializationAt F V y.proj).linear 𝕜
    (FiberBundle.mem_baseSet_trivializationAt F V y.proj)).map_smul c y.snd

/-- If `f` has derivative `f'` at `t`, then the curve `r ↦ f r • y` in the fibre of `y` has
velocity `(0, f' • ξ)` at `t`, read in the chart at `y`, where `ξ` is the fibre coordinate of
`y`. -/
theorem hasMFDerivAt_smul_curve (y : TotalSpace F V) {f : 𝕜 → 𝕜} {f' : 𝕜}
    (hf : HasDerivAt f f' t) :
    HasMFDerivAt 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ (⟨y.proj, f r • y.snd⟩ : TotalSpace F V)) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight ((0 : EB), f' • (trivializationAt F V y.proj y).2)) := by
  rw [TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff]
  -- Both the continuity and the derivative of the fibre coordinate reduce to those of
  -- `r ↦ f r • ξ`.
  refine ⟨(FiberBundle.continuousAt_totalSpace F _).2 ⟨continuousAt_const, ?_⟩,
    hasDerivAt_const t (extChartAt IB y.proj y.proj), ?_⟩ <;>
    rw [funext fun r ↦ trivializationAt_smul_snd y (f r)]
  exacts [hf.continuousAt.smul continuousAt_const, hf.smul_const _]

end VectorBundle

end Bundle.TotalSpace

namespace TauCeti.Manifold

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- **The velocity of a line in a fibre.** In the fibre of a vector bundle over `x`, the line
`r ↦ a + r • b` has velocity `(0, ξ)` at `r = 0`, read in the chart at `a`, where `ξ` is the fibre
coordinate of `b` in the trivialization at `x`. -/
theorem hasMFDerivAt_totalSpaceMk_add_smul (x : B) (a b : V x) :
    HasMFDerivAt 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ TotalSpace.mk' F x (a + r • b)) 0
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        ((0 : EB), (trivializationAt F V x).continuousLinearMapAt 𝕜 x b)) := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  -- In the trivialization at `x` the line is the affine line `r ↦ e a + r • e b`.
  have hcoord : (fun r : 𝕜 ↦ (e (TotalSpace.mk' F x (a + r • b))).2) =
      fun r ↦ e.continuousLinearMapAt 𝕜 x a + r • e.continuousLinearMapAt 𝕜 x b := by
    funext r
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hx, map_add, map_smul]
  -- The line stays in the fibre over `x`, by definition of its points.
  have hproj : (TotalSpace.mk' F x (a + (0 : 𝕜) • b)).proj = x := rfl
  rw [hasMFDerivAt_totalSpace_curve_iff]
  refine ⟨(FiberBundle.continuousAt_totalSpace F _).2 ⟨continuousAt_const, ?_⟩,
    hasDerivAt_const (0 : 𝕜) (extChartAt IB x x), ?_⟩
  · rw [hproj, hcoord]
    fun_prop
  · rw [hproj, hcoord]
    have h := ((hasDerivAt_id' (0 : 𝕜)).smul_const (e.continuousLinearMapAt 𝕜 x b)).const_add
      (e.continuousLinearMapAt 𝕜 x a)
    rwa [one_smul] at h

/-- In the fibre of a vector bundle over `x`, the velocity of the line `r ↦ a + r • b` at `r = 0`,
read in the chart at `a`, is `(0, ξ)`, where `ξ` is the fibre coordinate of `b` in the
trivialization at `x`. -/
theorem mfderiv_totalSpaceMk_add_smul_apply_one (x : B) (a b : V x) :
    mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ TotalSpace.mk' F x (a + r • b)) 0 (1 : 𝕜) =
      ((0 : EB), (trivializationAt F V x).continuousLinearMapAt 𝕜 x b) := by
  rw [(hasMFDerivAt_totalSpaceMk_add_smul x a b).mfderiv]
  -- `smulRight 1 v` sends `1` to `1 • v`; the tangent space is the type synonym `EB × F`.
  exact one_smul 𝕜 _

section Fibre

variable [IsRCLikeNormedField 𝕜] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **Constancy on one fibre.** If a function `s` on the total space of a vector bundle is
differentiable at every point of the fibre over `x`, with derivative zero on the vertical tangent
vectors there, then it takes on that fibre its value at the zero vector: along every line in the
fibre, `s` has derivative zero. Nothing is assumed about `s` away from the fibre. -/
theorem apply_mk_eq_apply_zeroSection_of_mvfderiv_eq_zero {s : TotalSpace F V → F'} {x : B}
    (hs : ∀ a : V x, MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F') s (TotalSpace.mk' F x a))
    (h : ∀ a : V x, ∀ v ∈ (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) (TotalSpace.mk' F x a)).ker,
      mvfderiv (IB.prod 𝓘(𝕜, F)) s (TotalSpace.mk' F x a) v = 0) (b : V x) :
    s (TotalSpace.mk' F x b) = s (zeroSection F V x) := by
  -- Along a line `r ↦ a + r • b` in the fibre over `x`, `s` is stationary at `r = 0`, as the
  -- velocity of the line is vertical.
  have hline (a : V x) : HasDerivAt (fun r : 𝕜 ↦ s (TotalSpace.mk' F x (a + r • b))) 0 0 := by
    have hc : HasFDerivAt (fun r : 𝕜 ↦ s (TotalSpace.mk' F x (a + r • b))) (0 : 𝕜 →L[𝕜] F') 0 :=
      (hasMFDerivAt_iff_hasFDerivAt.1 ((hs (a + (0 : 𝕜) • b)).hasMFDerivAt.comp (0 : 𝕜)
        (hasMFDerivAt_totalSpaceMk_add_smul (IB := IB) x a b))).congr_fderiv
          (ContinuousLinearMap.ext_ring ?_)
    · simpa using hc.hasDerivAt
    -- The velocity `(0, ξ)` of the line, as a tangent vector of the total space at `a`. The
    -- composite derivative at `1` is by definition the derivative of `s` at `1 • v`.
    let v : TangentSpace (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk' F x (a + (0 : 𝕜) • b)) :=
      ((0 : EB), (trivializationAt F V x).continuousLinearMapAt 𝕜 x b)
    change mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F') s _ ((1 : 𝕜) • v) = 0
    rw [one_smul, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    refine h (a + (0 : 𝕜) • b) v (LinearMap.mem_ker.2 ?_)
    -- The base component of `v` is zero.
    rw [ContinuousLinearMap.coe_coe, Bundle.mfderiv_proj_apply]
    rfl
  -- Hence `r ↦ s (r • b)` has derivative zero everywhere.
  have hd (r₀ : 𝕜) : HasDerivAt (fun r : 𝕜 ↦ s (TotalSpace.mk' F x (r • b))) 0 r₀ := by
    have h₀ := HasDerivAt.comp_sub_const r₀ r₀ (by rw [sub_self]; exact hline (r₀ • b))
    convert h₀ using 4 with r
    rw [← add_smul, add_sub_cancel]
  simpa [zeroSection] using is_const_of_fderiv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ by simpa using (hd r).hasFDerivAt.fderiv) 1 0

/-- **Functions with vanishing vertical derivative are constant on the fibres.** If a
differentiable function `s` on the total space of a vector bundle has derivative zero on every
vertical tangent vector, then its value at a point `z` is its value at the zero of the fibre
through `z`. -/
theorem apply_eq_apply_zeroSection_of_mvfderiv_eq_zero {s : TotalSpace F V → F'}
    (hs : MDifferentiable (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F') s)
    (h : ∀ z, ∀ v ∈ (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) z).ker,
      mvfderiv (IB.prod 𝓘(𝕜, F)) s z v = 0)
    (z : TotalSpace F V) : s z = s (zeroSection F V z.proj) := by
  obtain ⟨x, b⟩ := z
  exact apply_mk_eq_apply_zeroSection_of_mvfderiv_eq_zero (fun a ↦ hs (TotalSpace.mk' F x a))
    (fun a ↦ h (TotalSpace.mk' F x a)) b

end Fibre

end TauCeti.Manifold

namespace TauCeti.Manifold

/-- **The manifold derivative of a section.** A section `s` of a fibre bundle, differentiable at
`b` as a map into the total space, has derivative `u ↦ (u, c' u)` at `b`, read in the preferred
charts at `b` and at `s b`, where `c'` is the derivative at `b` of the fibre coordinate of `s` in
the preferred trivialization at `b`. -/
theorem mfderiv_totalSpaceMk {s : ∀ x, V x} {b : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b) :
    (mfderiv IB (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b : EB →L[𝕜] EB × F) =
      (ContinuousLinearMap.id 𝕜 EB).prod
        (mvfderiv IB (fun y ↦ (trivializationAt F V b (TotalSpace.mk' F y (s y))).2) b) := by
  refine (hasMFDerivAt_totalSpace_iff.2 ⟨?_, ?_⟩).mfderiv
  · -- The base map of a section is the identity.
    exact (hasMFDerivAt_id b).congr_mfderiv (ContinuousLinearMap.fst_comp_prod _ _).symm
  · set c := fun y ↦ (trivializationAt F V b (TotalSpace.mk' F y (s y))).2
    -- The fibre coordinate is valued in `F`, where `mfderiv` and `mvfderiv` agree.
    have key : (mfderiv IB 𝓘(𝕜, F) c b : EB →L[𝕜] F) = mvfderiv IB c b :=
      ContinuousLinearMap.ext fun u ↦
        ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply c b u).trans
          (NormedSpace.fromTangentSpace_apply _ _)).symm
    exact ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2.hasMFDerivAt.congr_mfderiv key

/-- In the preferred charts at `b` and at `s b`, the tangent space of the graph of a section `s`,
differentiable at `b`, is the graph of the derivative at `b` of its fibre coordinate in the
preferred trivialization at `b`. -/
theorem range_mfderiv_totalSpaceMk {s : ∀ x, V x} {b : B}
    (hs : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b) :
    LinearMap.range
        (mfderiv IB (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) b).toLinearMap =
      LinearMap.graph (mvfderiv IB
        (fun y ↦ (trivializationAt F V b (TotalSpace.mk' F y (s y))).2) b).toLinearMap := by
  -- In the model `EB × F` the derivative is the pair of the identity and the coordinate
  -- derivative, whose range is the graph of the latter.
  refine (congrArg (fun L : EB →L[𝕜] EB × F ↦ LinearMap.range L.toLinearMap)
    (mfderiv_totalSpaceMk hs)).trans ?_
  rw [LinearMap.graph_eq_range_prod]
  -- The coercion lemmas apply once `TangentSpace IB b` is unfolded to `EB`, which `exact` does.
  exact congrArg LinearMap.range ((ContinuousLinearMap.coe_prod _ _).trans
    (congrArg (LinearMap.prod · _) ContinuousLinearMap.coe_id))

end TauCeti.Manifold

end
