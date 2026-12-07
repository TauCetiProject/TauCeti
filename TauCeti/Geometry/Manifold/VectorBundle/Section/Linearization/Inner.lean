/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import TauCeti.Analysis.Complex.NondegenerateZeroDegree
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The metric pairing of a section at a zero

Let `V` be a real vector bundle over a manifold `M` with a continuous Riemannian metric, and let
`σ` be a section of `V`. This file proves a product rule at a zero
(`MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`): if `σ` is differentiable at `x` and
vanishes there, and `τ` is a section continuous at `x`, then `y ↦ ⟪σ y, τ y⟫` is differentiable at
`x` with derivative `v ↦ ⟪τ x, D v⟫`, where `D = TauCeti.sectionLinearization IM id σ x` is the
linearization of `σ` at its zero. Since `σ x = 0`, the variation of the metric and of `τ` does not
contribute, so only the continuity of the metric and of `τ` is needed. Near `x`, the pairing is a
continuous family of linear maps applied to the fibre coordinate of `σ` in the trivialization at
`x`, so both results follow from the zero-value derivative rule
`TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply` and its differentiability companion
`TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply`.

For a vector field, read as a section of the tangent bundle, the linearization at a point is the
chart derivative (`TauCeti.sectionLinearization_apply_eq_vectorFieldChartDerivative`).

For a pair of sections `(t₀, t₁)`, continuous at a zero `x` of `σ`, the frame coordinates
`⟪t₀, σ⟫ + ⟪t₁, σ⟫ i` of `σ`, read along a map `γ` of the complex plane with `γ 0 = x`, therefore
have derivative `A ∘ D ∘ dγ` at `0`, where `A v = ⟪t₀ x, v⟫ + ⟪t₁ x, v⟫ i` is the frame coordinate
at `x` (`MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`). This is the map of
the plane whose direction loops around `0` measure the winding number of `σ` around its zero.
When this derivative has nonzero determinant, the planar theorem
`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det` computes that winding number as the sign
of the determinant (`MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero`).

## Main results

* `MDifferentiableAt.inner_bundle_of_eq_zero`,
  `MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`: the derivative of the metric
  pairing of a section with another at a zero of the first.
* `MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`: the derivative at a zero
  of the frame coordinates of a section, read along a map of the complex plane.
* `MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero`: around a zero with
  invertible frame-coordinate derivative, the loops of directions of a section have degree the
  sign of its determinant.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology RealInnerProductSpace

namespace TauCeti

variable {EM HM M F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V] {σ τ : Π x, V x} {x : M}

/-- Near a zero `x` of `σ`, the metric pairing of `σ` with a section `τ` continuous at `x` is
`y ↦ c y (u y)`, where `u` is the fibre coordinate of `σ` in the trivialization at `x` and
`c y = ⟪τ y, ·⟫` is read through the inverse trivialization. Here `u` is differentiable and
vanishes at `x`, `c` is continuous at `x`, and `c x` applied to the derivative of `u` is
`⟪τ x, D ·⟫`, where `D` is the linearization of `σ` at `x`. -/
private theorem exists_eventuallyEq_clm_apply_inner_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x) :
    ∃ (c : M → F →L[ℝ] ℝ) (u : M → F),
      (fun y ↦ c y (u y)) =ᶠ[𝓝 x] (fun y ↦ ⟪σ y, τ y⟫) ∧ ContinuousAt c x ∧
        MDifferentiableAt IM 𝓘(ℝ, F) u x ∧ u x = 0 ∧
        ∀ v, c x (mvfderiv IM u x v) = ⟪τ x, sectionLinearization (F := F) IM id σ x v⟫ := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine ⟨fun y ↦ innerSL ℝ (τ y) ∘L e.symmL ℝ y, fun y ↦ (e ⟨y, σ y⟩).2, ?_,
    e.continuousAt_innerSL_comp_symmL hx hτ,
    ((mdifferentiableAt_totalSpace_iff IM _).1 hσ).2, ?_, fun v ↦ ?_⟩
  · filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Trivialization.symmL_apply _ hy,
      e.symm_apply_apply_mk hy, real_inner_comm]
  · beta_reduce
    rw [hσ₀]
    exact congrArg Prod.snd (e.zeroSection ℝ hx)
  · rw [sectionLinearization_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    -- The linearization is read in the trivialization at `id x`, which is `e`.
    rfl

/-- **The metric pairing at a zero is differentiable.** If a section `σ` of a continuous
Riemannian bundle is differentiable at a zero `x` and `τ` is continuous at `x`, then the pairing
`y ↦ ⟪σ y, τ y⟫` is differentiable at `x`. -/
theorem _root_.MDifferentiableAt.inner_bundle_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x) :
    MDifferentiableAt IM 𝓘(ℝ) (fun y ↦ ⟪σ y, τ y⟫) x := by
  obtain ⟨c, u, hf, hc, hu, hu₀, -⟩ := exists_eventuallyEq_clm_apply_inner_of_eq_zero hσ hσ₀ hτ
  exact mdifferentiableAt_of_eventuallyEq_clm_apply hf hc hu hu₀

/-- **The product rule at a zero.** If a section `σ` of a continuous Riemannian bundle is
differentiable at a zero `x` and `τ` is continuous at `x`, then the derivative at `x` of the
pairing `y ↦ ⟪σ y, τ y⟫` in the direction `v` is `⟪τ x, D v⟫`, where `D` is the linearization of
`σ` at `x`. Neither the metric nor `τ` needs to be differentiable. -/
theorem _root_.MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x)
    (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ ⟪σ y, τ y⟫) x v = ⟪τ x, sectionLinearization (F := F) IM id σ x v⟫ := by
  obtain ⟨c, u, hf, hc, hu, hu₀, hcu⟩ := exists_eventuallyEq_clm_apply_inner_of_eq_zero hσ hσ₀ hτ
  rw [mvfderiv_eq_comp_of_eventuallyEq_clm_apply hf hc hu hu₀]
  exact hcu v

/-- **The frame coordinates of a section at a zero.** Let `σ` be a section of a continuous
Riemannian bundle, differentiable at a zero `x`, and let `t₀, t₁` be sections continuous at `x`.
Along a map `γ` of the complex plane with `γ 0 = x`, differentiable at `0`, the frame coordinates
`w ↦ ⟪t₀, σ⟫ + ⟪t₁, σ⟫ i` at `γ w` have derivative `A ∘ D ∘ dγ` at `0`, where `D` is the
linearization of `σ` at `x` and `A v = ⟪t₀ x, v⟫ + ⟪t₁ x, v⟫ i`. -/
theorem _root_.MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) {t : Fin 2 → Π x, V x}
    (ht : ∀ i, ContinuousAt (fun y ↦ TotalSpace.mk' F y (t i y)) x)
    {γ : ℂ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℂ) IM γ 0) (hγ₀ : γ 0 = x) :
    HasFDerivAt (fun w ↦ (⟪t 0 (γ w), σ (γ w)⟫ : ℂ) + ⟪t 1 (γ w), σ (γ w)⟫ * Complex.I)
      (((innerSL ℝ (t 0 x)).smulRight (1 : ℂ) + (innerSL ℝ (t 1 x)).smulRight Complex.I).comp
        ((sectionLinearization (F := F) IM id σ x).comp (mfderiv 𝓘(ℝ, ℂ) IM γ 0))) 0 := by
  subst hγ₀
  -- Typing the derivatives as maps on `ℂ` keeps the tangent-space instances of
  -- `TangentSpace 𝓘(ℝ, ℂ) 0` out of the sum and product rules below.
  let L (i : Fin 2) : ℂ →L[ℝ] ℝ :=
    (mvfderiv IM (fun y ↦ ⟪σ y, t i y⟫) (γ 0)).comp (mfderiv 𝓘(ℝ, ℂ) IM γ 0)
  have hd (i : Fin 2) : HasFDerivAt ((fun y ↦ ⟪σ y, t i y⟫) ∘ γ) (L i) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1
      ((hσ.inner_bundle_of_eq_zero hσ₀ (ht i)).hasMFDerivAt.comp 0 hγ.hasMFDerivAt)
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 1)).mul_const Complex.I)
  refine (hc.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w
    -- The composites are evaluated by `change`: the composition lemmas do not fire through the
    -- tangent-space instances of `TangentSpace IM (γ 0)`, which is `EM` by definition.
    change ((mvfderiv IM (fun y ↦ ⟪σ y, t 0 y⟫) (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w) : ℝ) : ℂ) +
        Complex.I * (mvfderiv IM (fun y ↦ ⟪σ y, t 1 y⟫) (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w) : ℝ) =
      ((innerSL ℝ (t 0 (γ 0))).smulRight (1 : ℂ) + (innerSL ℝ (t 1 (γ 0))).smulRight Complex.I)
        (sectionLinearization (F := F) IM id σ (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w))
    rw [hσ.mvfderiv_inner_bundle_apply_of_eq_zero hσ₀ (ht 0),
      hσ.mvfderiv_inner_bundle_apply_of_eq_zero hσ₀ (ht 1)]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Complex.real_smul, mul_one]
    ring
  · simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, real_inner_comm]

/-- **The winding number of a section around a zero.** Let `σ` be a section of a continuous
Riemannian bundle, differentiable at a zero `p`, let `t₀, t₁` be sections continuous at `p`, and
let `g : ℝ² → M` be differentiable at `0` with `g 0 = p`. Let `L` be the real-linear map
`w ↦ ⟪t₀ p, D (dg (e w))⟫ + ⟪t₁ p, D (dg (e w))⟫ i` of `ℂ`, where `D` is the linearization of `σ`
at `p` and `e` identifies `ℂ` with `ℝ²` by `Complex.orthonormalBasisOneI`. If `det L ≠ 0`, then
for every small `r > 0`, every loop `d` of directions of `σ` in the frame `t` along the circle of
radius `r`, `d ζ = ⟪t₀, σ / ‖σ‖⟫ + ⟪t₁, σ / ‖σ‖⟫ i` at `g (e (r ζ))`, has degree `sign (det L)`. -/
theorem _root_.MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero {p : M}
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) p)
    (hσ₀ : σ p = 0) {t : Fin 2 → Π x, V x}
    (ht : ∀ i, ContinuousAt (fun y ↦ TotalSpace.mk' F y (t i y)) p)
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0)
    (hg₀ : g 0 = p) {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ w, L w = ((innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I) (sectionLinearization (F := F) IM id σ p
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0 (Complex.orthonormalBasisOneI.repr w))))
    (hL₀ : L.det ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : C(Circle, Circle), (∀ ζ : Circle,
      (d ζ : ℂ) = ⟪t 0 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ +
        ⟪t 1 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ * Complex.I) →
      Circle.degree d.toBasedLoop = SignType.sign L.det := by
  subst hg₀
  set e := Complex.orthonormalBasisOneI.repr
  -- `g ∘ e` has derivative `dg ∘ e` at `0`.
  have hge : HasMFDerivAt 𝓘(ℝ, ℂ) IM (fun w ↦ g (e w)) 0
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0).comp
        (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    rw [← map_zero e] at hg
    have h := hg.hasMFDerivAt.comp 0 e.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    rwa [map_zero] at h
  -- The frame coordinates of `σ` along `g ∘ e` vanish at `0`, with derivative `L` there.
  have hc : HasFDerivAt (fun w ↦ (⟪t 0 (g (e w)), σ (g (e w))⟫ : ℂ) +
      ⟪t 1 (g (e w)), σ (g (e w))⟫ * Complex.I) L 0 := by
    refine (hσ.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero hσ₀ ht hge.mdifferentiableAt
      (by rw [map_zero])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    -- The composite is evaluated by `change`: the composition lemmas do not fire through the
    -- tangent-space instances.
    change ((innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) + (innerSL ℝ (t 1 (g 0))).smulRight Complex.I)
      (sectionLinearization (F := F) IM id σ (g 0)
        (mfderiv 𝓘(ℝ, ℂ) IM (fun w ↦ g (e w)) 0 w)) = L w
    rw [hge.mfderiv, hL]
    rfl
  have hc₀ : (⟪t 0 (g (e 0)), σ (g (e 0))⟫ : ℂ) + ⟪t 1 (g (e 0)), σ (g (e 0))⟫ * Complex.I = 0 := by
    rw [map_zero, hσ₀]
    simp
  -- By the planar theorem, small direction loops of the frame coordinates have degree
  -- `sign (det L)`; the loop `d` is such a direction loop.
  filter_upwards [hc.eventually_degree_toBasedLoop_eq_sign_det hc₀ hL₀] with r hr d hd
  refine hr d fun ζ ↦ ?_
  rw [zero_add]
  exact eq_inner_add_inner_mul_I_div_norm_of_norm_eq_one (Circle.norm_coe (d ζ)) (hd ζ)

end TauCeti
