/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.Pullback
-- Private: used only inside proofs.
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Pullbacks of `C^n` Riemannian bundles along `C^n` maps

The fibres of the pullback `f *ᵖ E` of a vector bundle `E` along a map `f` carry the inner products
of the fibres of `E` (`Bundle.Pullback.instInnerProductSpace`). When these depend continuously on
the base point, so do those of the pullback (`Bundle.Pullback.instIsContinuousRiemannianBundle`).
This file proves the `C^n` analogue: along a `C^n` map `f`, the pullback of a `C^n` Riemannian
bundle is a `C^n` Riemannian bundle (`Bundle.Pullback.isContMDiffRiemannianBundle`). A `C^n` family
`g` of bilinear forms defining the inner products of `E` pulls back to the family `x ↦ g (f x)`,
which in the pulled-back chart at `x₀` reads, near `x₀`, as `g` does in the chart of `E` at `f x₀`
(`ContinuousLinearMap.inCoordinates_pullback_of_mem₂`).

## Main results

* `Bundle.Pullback.isContMDiffRiemannianBundle`: the pullback of a `C^n` Riemannian bundle along a
  `C^n` map is a `C^n` Riemannian bundle.
-/

public section

open Bundle ContinuousLinearMap Filter
open scoped Manifold Topology

namespace Bundle.Pullback

variable {EB HB B EX HX X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type*} [FunLike K X B] [ContinuousMapClass K X B] {n : WithTop ℕ∞}

/-- **The pullback of a `C^n` Riemannian bundle along a `C^n` map**, with the fibre inner products
of the original bundle, is a `C^n` Riemannian bundle. -/
theorem isContMDiffRiemannianBundle [h : IsContMDiffRiemannianBundle IB n F E] {f : K}
    (hf : ContMDiff IX IB n f) : IsContMDiffRiemannianBundle IX n F ((f : X → B) *ᵖ E) := by
  obtain ⟨g, hg, hgi⟩ := h.exists_contMDiff
  refine ⟨⟨fun x ↦ g (f x), fun x₀ ↦ ?_, fun x v w ↦ hgi (f x) v w⟩⟩
  have hc := (hg (f x₀)).comp x₀ (hf x₀)
  rw [contMDiffAt_hom_bundle] at hc ⊢
  refine ⟨contMDiffAt_id, hc.2.congr_of_eventuallyEq ?_⟩
  have hmem := (trivializationAt F E (f x₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
  filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds hmem] with x hx
  exact inCoordinates_pullback_of_mem₂ f x₀ x (g (f x)) hx hx

end Bundle.Pullback
