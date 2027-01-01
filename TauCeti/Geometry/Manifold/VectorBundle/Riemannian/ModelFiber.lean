/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Smooth fibre metrics and changes of the model fibre

A `C^n` Riemannian metric on a vector bundle `V` of finite rank stays `C^n` when the model fibre
`F` of `V` is replaced by a continuously linearly equivalent space `G`
(`IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv`). The fibres and their inner
products do not change, and the two bundle structures have the same `C^n` sections
(`Bundle.contMDiff_modelFiber_section_iff`), so the metric pairs the `C^n` sections of the new
structure to `C^n` functions, which characterizes `C^n` metrics
(`TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂`).

This lets one assume that the model fibre of a bundle with a smooth metric is a Euclidean space.
-/

public section

open Bundle Topology
open scoped Manifold ContDiff

variable {EB H B F G : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
  [TopologicalSpace (TotalSpace G V)]

/-- **A change of the model fibre preserves `C^n` metrics.** If the fibres of a vector bundle `V`
of finite rank carry inner products forming a `C^n` metric for the model fibre `F`, then they form a
`C^n` metric for the bundle structure with model fibre `G` transported along a continuous linear
equivalence `L : F ≃L[ℝ] G`. -/
theorem IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv
    [IsContMDiffRiemannianBundle I n F V] (L : F ≃L[ℝ] G)
    (hi : IsInducing fun p : TotalSpace G V ↦ TotalSpace.mk' F p.proj p.snd) :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    IsContMDiffRiemannianBundle I n G V := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  have : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  have : ContMDiffVectorBundle n G V I :=
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv L hi
  have : FiniteDimensional ℝ G := L.toLinearEquiv.finiteDimensional
  obtain ⟨g, hg, hgV⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := n) (F := F)
    (E := V)
  -- Sections that are `C^n` for `G` are `C^n` for `F`, where the metric pairs them smoothly.
  refine ⟨⟨g, fun x ↦ TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂ fun U W hU hW ↦ ?_,
    hgV⟩⟩
  exact (hg x).clm_bundle_apply₂_trivial
    ((contMDiffAt_modelFiber_section_iff (f := id) L hi).1 hU)
    ((contMDiffAt_modelFiber_section_iff (f := id) L hi).1 hW)
