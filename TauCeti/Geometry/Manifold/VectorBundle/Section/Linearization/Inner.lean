/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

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

## Main results

* `MDifferentiableAt.inner_bundle_of_eq_zero`,
  `MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`: the derivative of the metric
  pairing of a section with another at a zero of the first.
* `MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`: the derivative at a zero
  of the frame coordinates of a section, read along a map of the complex plane.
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

/-- The pairing with a section `τ` continuous at `x`, read through the inverse trivialization at
`x`, is continuous at `x`: against each fixed `w` it pairs `τ` with the section of constant
coordinates `w`. -/
private theorem continuousAt_innerSL_comp_symmL_trivializationAt
    (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x) :
    ContinuousAt (fun y ↦ innerSL ℝ (τ y) ∘L (trivializationAt F V x).symmL ℝ y) x := by
  set e := trivializationAt F V x
  have hx : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  rw [continuousAt_clm_apply]
  intro w
  have hw : ContinuousAt (fun y ↦ TotalSpace.mk' F y (e.symm y w)) x :=
    (e.continuousOn_symm.continuousAt (prod_mem_nhds hx univ_mem)).comp
      (f := fun y ↦ (y, w)) (by fun_prop)
  refine (hτ.inner_bundle hw).congr ?_
  filter_upwards [hx] with y hy
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Trivialization.symmL_apply _ hy]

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
    continuousAt_innerSL_comp_symmL_trivializationAt hτ,
    ((mdifferentiableAt_totalSpace IM _).1 hσ).2, ?_, fun v ↦ ?_⟩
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
  have hd (i : Fin 2) : HasFDerivAt ((fun y ↦ ⟪σ y, t i y⟫) ∘ γ)
      ((mvfderiv IM (fun y ↦ ⟪σ y, t i y⟫) (γ 0)).comp (mfderiv 𝓘(ℝ, ℂ) IM γ 0)) 0 :=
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

end TauCeti
