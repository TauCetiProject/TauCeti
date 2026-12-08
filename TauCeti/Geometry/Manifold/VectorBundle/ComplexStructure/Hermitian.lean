/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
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

The metric is the pullback, along the identification `J.fiberEquiv` of `J.Fiber` with `V`, of the
average `(g + J^* g) / 2` of the inner product `g` of `V` and its pullback along `J`. Both
pullbacks are pullbacks of a `C^n` bilinear field along a `C^n` field of linear maps
(`ContMDiffAt.bilinearComp_bundle`), the identification being `C^n` when `J` is
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffAt_hom_fiberEquiv`).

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
  let : ∀ b, IsNormableSpace ℝ (J.Fiber b) := fun b ↦ (J.fiberEquiv b).isNormableSpace
  refine ⟨⟨J.riemannianMetric.inner, fun b₀ ↦ ?_,
    fun b u v ↦ (J.inner_def b u v).trans (J.riemannianMetric_inner_apply b u v).symm⟩⟩
  -- The average `(g + J^* g) / 2` of the inner product `g` of `V`, pulled back to `J.Fiber`.
  have hg : ContMDiffAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n (fun b ↦ TotalSpace.mk'
      (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] V b →L[ℝ] ℝ) b (innerSL ℝ)) b₀ :=
    IsContMDiffRiemannianBundle.contMDiff_innerSL b₀
  have hβ := ((hg.add_section (hg.bilinearComp_bundle (hJ b₀))).const_smul_section
    (a := (2⁻¹ : ℝ))).bilinearComp_bundle (J.contMDiffAt_hom_fiberEquiv G (hJ b₀))
  refine hβ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦
    congrArg (TotalSpace.mk' (G →L[ℝ] G →L[ℝ] ℝ) b) ?_)
  ext u v
  simp only [riemannianMetric_inner_apply, ContinuousLinearMap.bilinearComp_apply, Pi.smul_apply,
    Pi.add_apply, smul_apply, add_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
  rw [innerSL_apply_apply, innerSL_apply_apply]

end TauCeti.Bundle.ContinuousComplexStructure
