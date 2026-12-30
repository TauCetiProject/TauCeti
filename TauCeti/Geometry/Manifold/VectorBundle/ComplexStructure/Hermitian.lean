/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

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

The metric is the Hermitian average
(`Bundle.ContMDiffRiemannianMetric.hermitianAverage`) of the pullback
(`Bundle.ContMDiffRiemannianMetric.pullbackBundleEquiv`) of the inner product of `V` along the
identification `J.fiberEquiv` of `J.Fiber` with `V`, which is `C^n` when `J` is
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffAt_hom_fiberEquiv`): multiplication by `i`
on `J.Fiber` is `J` on `V`, so this average is `(g + J^* g) / 2`.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.isContMDiffRiemannianBundle_fiber`: `J.Fiber` is a
  `C^n` Riemannian bundle when `V` is one and `J` is `C^n`.
* `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_totalSpace_fiberIsometryOfIntertwines`: a
  `C^n` family of real linear isometries that intertwine two `C^n` complex structures gives a `C^n`
  family of complex linear isometries.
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
  have hfib : ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun b ↦ J.Fiber b →L[ℝ] V b) b
        (J.fiberEquiv b : J.Fiber b →L[ℝ] V b)) :=
    fun _ ↦ J.contMDiffAt_hom_fiberEquiv G hJ.contMDiffAt
  -- The Hermitian average of the inner product of `V`, pulled back to `J.Fiber`.
  let g := ((_root_.Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace IB n F V)
    |>.pullbackBundleEquiv J.fiberEquiv hfib).hermitianAverage
  have hg : g.inner = J.riemannianMetric.inner := by
    funext b
    ext u v
    simp [g]
  exact ⟨⟨J.riemannianMetric.inner, hg ▸ g.contMDiff, J.inner_eq_riemannianMetric_inner⟩⟩

/-- If `J` and `K` are `C^n` and the real linear isometries `L b : V b → W (f b)` are `C^n` on total
spaces, then so are the complex linear isometries `J.fiberIsometryOfIntertwines K L hL`. -/
theorem contMDiff_totalSpace_fiberIsometryOfIntertwines
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)))
    {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
    {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {W : B' → Type*} [∀ b, NormedAddCommGroup (W b)] [∀ b, InnerProductSpace ℝ (W b)]
    [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ F' = 2 * finrank ℂ G')] {K : ContinuousComplexStructure F' W}
    (hK : ContMDiff IB' (IB'.prod 𝓘(ℝ, F' →L[ℝ] F')) n
      (fun b ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun b ↦ W b →L[ℝ] W b) b (K b)))
    {f : B → B'} (L : ∀ b, V b →ₗᵢ[ℝ] W (f b)) (hL : ∀ b v, L b (J b v) = K (f b) (L b v))
    (hc : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB'.prod 𝓘(ℝ, F')) n
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' (f p.proj) (L p.proj p.snd)) :
    ContMDiff (IB.prod 𝓘(ℝ, G)) (IB'.prod 𝓘(ℝ, G')) n fun p : TotalSpace G J.Fiber ↦
      TotalSpace.mk' G' (f p.proj) (J.fiberIsometryOfIntertwines K L hL p.proj p.snd) :=
  -- `hL` and `hc` are read for the maps `(L b).toContinuousLinearMap`, which apply as `L b` by
  -- definition.
  (J.contMDiff_totalSpace_fiberMapOfIntertwines G hJ G' hK
    (L := fun b ↦ (L b).toContinuousLinearMap) hL hc).congr fun p ↦
      congrArg (TotalSpace.mk' G' (f p.proj))
        (J.fiberIsometryOfIntertwines_apply K L hL p.proj p.snd)

end TauCeti.Bundle.ContinuousComplexStructure
