/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Smoothness of the Hermitian fibre metric of the complex bundle of a complex structure

Let `V` be a real vector bundle over a manifold `B` whose fibres carry inner products, and let `J`
be a continuous complex structure on `V`. The complex vector bundle `J.Fiber` carries the fibre
metric `⟪u, v⟫_J = (⟪u, v⟫ + ⟪J u, J v⟫) / 2`
(`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`), for which multiplication by `i` is
orthogonal. This file shows that it is as regular as the data: if the inner products of `V` form a
`C^n` Riemannian bundle and `J` is a `C^n` section of the endomorphism bundle of `V`, then
`J.Fiber`, viewed as a real vector bundle, is a `C^n` Riemannian bundle
(`TauCeti.Bundle.ContinuousComplexStructure.isContMDiffRiemannianBundle_fiber`).

Together with the smoothness of `J.Fiber` as a vector bundle
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_fiber`), this is what the
analysis of real Cauchy–Riemann operators on Hermitian bundles over a Riemann surface asks of a
complex bundle: a smooth fibre metric for which `i` is orthogonal. For a pseudoholomorphic curve
`f`, with `V` the pullback of the tangent bundle of the target and `J` the pulled-back almost
complex structure, `J.Fiber` is the bundle `f^*(TN, J)` on which the linearized operator `D_f` acts.

## The argument

Read in the trivialization of `J.Fiber` at `b₀`, near `b₀` the metric is the pullback, along the
`C^n` family `A b ∘ M` of linear maps, of the average `(g b + J' b^* (g b)) / 2` of the inner
product `g` of `V` and its pullback along `J`, both read in the trivialization of `V` at `b₀`
(`TauCeti.Bundle.ContinuousComplexStructure.inCoordinates_riemannianMetric_inner`). Pulling a
bilinear form back along a linear map is smooth in the two (`ContDiffOn.clm_bilinearComp`).

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.isContMDiffRiemannianBundle_fiber`: `J.Fiber` is a
  `C^n` Riemannian bundle when `V` is one and `J` is `C^n`.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Module
open scoped Manifold ContDiff Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  {n : ℕ∞ω} (J : ContinuousComplexStructure F V)

open scoped _root_.Bundle in
/-- **The complex bundle `J.Fiber` is a `C^n` Riemannian bundle** when the inner products of `V`
form a `C^n` Riemannian bundle and `J` is a `C^n` section of the endomorphism bundle of `V`: its
fibre metric, the average of the inner product of `V` over `J`, is then `C^n`. -/
theorem isContMDiffRiemannianBundle_fiber [IsContMDiffRiemannianBundle IB n F V]
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b))) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    IsContMDiffRiemannianBundle IB n G J.Fiber := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  have := FiniteDimensional.completeSpace ℝ F
  refine ⟨⟨J.riemannianMetric.inner, fun b₀ ↦ ?_,
    fun b u v ↦ (J.inner_def b u v).trans (J.riemannianMetric_inner_apply b u v).symm⟩⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hJ' : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.coord b₀) b₀ := by
    rw [funext (J.coord_eq_inCoordinates b₀)]
    exact ((contMDiffAt_hom_bundle _).1 (hJ b₀)).2
  have hA : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀) b₀ :=
    contMDiffWithinAt_univ.1 (J.contMDiffWithinAt_complexLinearPart_self
      (hJ b₀).contMDiffWithinAt)
  -- The inner product of `V` read in its trivialization at `b₀`.
  set gc := fun b ↦ ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ) F V (F →L[ℝ] ℝ)
    (fun b ↦ V b →L[ℝ] ℝ) b₀ b b₀ b (innerSL ℝ) with hgc
  have hg₀ : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n gc b₀ :=
    ((contMDiffAt_hom_bundle _).1 (IsContMDiffRiemannianBundle.contMDiff_innerSL b₀)).2
  clear_value gc
  have hT : ContMDiffAt IB 𝓘(ℝ, G →L[ℝ] F) n (fun b ↦ (J.complexLinearPart b₀ b).comp
      (J.modelEquiv G b₀ : G →L[ℝ] F)) b₀ :=
    hA.clm_comp contMDiffAt_const
  -- Pulling a bilinear form back along a linear map is jointly smooth in the two.
  have hPF : ContDiff ℝ n fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (F →L[ℝ] F) ↦
      p.1.bilinearComp p.2 p.2 :=
    contDiffOn_univ.1 (contDiffOn_fst.clm_bilinearComp contDiffOn_snd contDiffOn_snd)
  have hPG : ContDiff ℝ n fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (G →L[ℝ] F) ↦
      p.1.bilinearComp p.2 p.2 :=
    contDiffOn_univ.1 (contDiffOn_fst.clm_bilinearComp contDiffOn_snd contDiffOn_snd)
  have hJg : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n
      (fun b ↦ (gc b).bilinearComp (J.coord b₀ b) (J.coord b₀ b)) b₀ :=
    hPF.comp_contMDiffAt (f := fun b ↦ (gc b, J.coord b₀ b)) (hg₀.prodMk_space hJ')
  have hG : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n (fun b ↦ (2⁻¹ : ℝ) •
      (gc b + (gc b).bilinearComp (J.coord b₀ b) (J.coord b₀ b))) b₀ :=
    (contDiff_const_smul (2⁻¹ : ℝ)).comp_contMDiffAt (hg₀.add hJg)
  refine (hPG.comp_contMDiffAt
    (f := fun b ↦ ((2⁻¹ : ℝ) • (gc b + (gc b).bilinearComp (J.coord b₀ b) (J.coord b₀ b)),
      (J.complexLinearPart b₀ b).comp (J.modelEquiv G b₀ : G →L[ℝ] F)))
    (hG.prodMk_space hT)).congr_of_eventuallyEq ?_
  filter_upwards [(J.isOpen_unitSet b₀).mem_nhds (J.mem_unitSet_self b₀)] with b hb
  rw [J.inCoordinates_riemannianMetric_inner G hb, hgc]
  -- The composite evaluates to the formula by `Function.comp` and the pair projections.
  rfl

end TauCeti.Bundle.ContinuousComplexStructure
