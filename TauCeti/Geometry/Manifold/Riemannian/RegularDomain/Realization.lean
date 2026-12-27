/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Gluing.Boundary.Collar.Extension
import TauCeti.Geometry.Manifold.Gluing.Boundary.Double.DefiningFunction
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Extension

/-!
# Riemannian manifolds with boundary as regular domains

Every Hausdorff second-countable smooth Riemannian manifold with boundary `(M, g)`, modelled on the
half-space `𝓡∂ (n + 1)`, is a regular domain in a boundaryless Riemannian manifold of the same
dimension (`TauCeti.exists_isSmoothEmbedding_regularDomain`): there are a Hausdorff
second-countable boundaryless Riemannian manifold `(N, G)` modelled on `ℝⁿ⁺¹`, a smooth function
`ρ : N → ℝ` with regular value `0`, and a smooth embedding `j : M → N` with image `{ρ ≥ 0}`, with
`j(∂M) = {ρ = 0}` and `j^* G = g`. The ambient manifold `N` is compact when `M` is, and connected
as well when `M` is compact and connected.

This lets the geometry of `(M, g)` at its boundary be studied with the tools of a manifold without
boundary, such as its geodesic flow, applied to the regular domain `{ρ ≥ 0}`.

The ambient manifold is glued from `M` and a second piece along `∂M`, with a smooth collar of `M`:
the collar extension `M ∪ (∂M × [0, 1))` in general, and the double `M ∪_{∂M} M` when `M` is
compact with nonempty boundary. A seam defining function of the gluing is the function `ρ`, and it
identifies `M` with the regular sublevel `{-ρ ≤ 0}`. The metric `g`, transported to this sublevel,
extends to the ambient manifold by
`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv_eq_of_diffeomorph_scalarRegularSublevel`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.8.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. (2) 194 (2021), Section 1.
-/

public section

open Bundle CategoryTheory Limits Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

universe u

attribute [local instance] halfOpenCylinderChartedSpace isManifold_halfOpenCylinder
  isManifold_boundary

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The realisation of `M` in a gluing `M ∪_e P` along `∂M` with a seam defining function `ρ`:
the ambient manifold is the gluing, the embedding is the inclusion of `M`, and the metric is any
extension of the metric of `M`. -/
private theorem exists_isSmoothEmbedding_regularDomain_of_isSeamDefiningFunction
    {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (n + 1)) P]
    [IsManifold (𝓡∂ (n + 1)) ∞ P] [T2Space P] [SecondCountableTopology P]
    {c : SmoothCollar n ∞ M} {d : SmoothCollar n ∞ P}
    {e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary P)}
    {ρ : BoundaryPushout e.toHomeomorph → ℝ} (hρ : BoundaryPushout.IsSeamDefiningFunction c d e ρ)
    (hcpt : CompactSpace M → CompactSpace (BoundaryPushout e.toHomeomorph))
    (hconn : CompactSpace M → ConnectedSpace M →
      ConnectedSpace (BoundaryPushout e.toHomeomorph)) :
    ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N)
      (_ : IsManifold (𝓡 (n + 1)) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (n + 1)) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun y : N ↦ TangentSpace (𝓡 (n + 1)) y))
      (ρ : N → ℝ) (j : M → N),
      ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ ρ ∧ IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) ρ 0 ∧
      Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ j ∧
      range j = {y | 0 ≤ ρ y} ∧ j '' (𝓡∂ (n + 1)).boundary M = {y | ρ y = 0} ∧
      (∀ (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        ⟪mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) j x v, mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) j x w⟫_ℝ =
          ⟪v, w⟫_ℝ) ∧
      (CompactSpace M → CompactSpace N) ∧
      (CompactSpace M → ConnectedSpace M → ConnectedSpace N) := by
  let := BoundaryPushout.chartedSpace c d e
  have := BoundaryPushout.isManifold c d e (k := ∞)
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 (n + 1))
    (M := BoundaryPushout e.toHomeomorph)
  -- `M` is the regular sublevel `{-ρ ≤ 0}`, and the inclusion of `M` is `Φ` followed by the
  -- inclusion of the sublevel.
  let Φ := hρ.sublevelDiffeomorph
  have hΦ : Subtype.val ∘ Φ = pushout.inl (BoundaryPushout.seamInl M)
      (BoundaryPushout.seamInr e.toHomeomorph) :=
    funext hρ.coe_sublevelDiffeomorph_apply
  obtain ⟨G, hG⟩ :=
    exists_contMDiffRiemannianMetric_inner_mfderiv_eq_of_diffeomorph_scalarRegularSublevel
      hρ.isRegularValue_neg finrank_euclideanSpace_fin hρ.contMDiff.neg Φ
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
        (F := EuclideanSpace ℝ (Fin (n + 1))) (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x))
  let : RiemannianBundle (fun y : BoundaryPushout e.toHomeomorph ↦ TangentSpace (𝓡 (n + 1)) y) :=
    ⟨G.toRiemannianMetric⟩
  refine ⟨BoundaryPushout e.toHomeomorph, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ρ, _, hρ.contMDiff,
    hρ.isRegularValue, BoundaryPushout.isSmoothEmbedding_inl c d e (by simp),
    ext fun _ ↦ hρ.nonneg_iff.symm, ext fun _ ↦ hρ.eq_zero_iff.symm, fun x v w ↦ ?_, hcpt, hconn⟩
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle, ← hΦ, Function.comp_apply]
  exact (hG x v w).trans
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner x v w)

/-- **The realisation theorem.** Every Hausdorff second-countable smooth Riemannian manifold with
boundary `(M, g)`, modelled on the half-space `𝓡∂ (n + 1)`, embeds isometrically, by a smooth
embedding `j`, onto the regular domain `{ρ ≥ 0}` of a smooth function `ρ` with regular value `0`
on a Hausdorff second-countable boundaryless smooth Riemannian manifold `N` modelled on `ℝⁿ⁺¹`, in
the universe of `M`, with `j(∂M) = {ρ = 0}`. The manifold `N` is compact when `M` is, and
connected when `M` is compact and connected. -/
theorem exists_isSmoothEmbedding_regularDomain :
    ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N)
      (_ : IsManifold (𝓡 (n + 1)) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (n + 1)) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun y : N ↦ TangentSpace (𝓡 (n + 1)) y))
      (ρ : N → ℝ) (j : M → N),
      ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ ρ ∧ IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) ρ 0 ∧
      Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ j ∧
      range j = {y | 0 ≤ ρ y} ∧ j '' (𝓡∂ (n + 1)).boundary M = {y | ρ y = 0} ∧
      (∀ (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x),
        ⟪mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) j x v, mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) j x w⟫_ℝ =
          ⟪v, w⟫_ℝ) ∧
      (CompactSpace M → CompactSpace N) ∧
      (CompactSpace M → ConnectedSpace M → ConnectedSpace N) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  obtain ⟨c⟩ := nonempty_smoothCollar (n := n) (M := M)
  by_cases hM : CompactSpace M ∧ Nonempty ((𝓡∂ (n + 1)).boundary M)
  · -- A compact `M` with nonempty boundary is realised in its double.
    obtain ⟨hMc, hne⟩ := hM
    have : CompactSpace ((𝓡∂ (n + 1)).boundary M) := isCompact_iff_compactSpace.1
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isCompact
    obtain ⟨ρ, hρ, -⟩ := c.exists_isSeamDefiningFunction_double zero_lt_one
    exact exists_isSmoothEmbedding_regularDomain_of_isSeamDefiningFunction hρ
      (fun _ ↦ inferInstance) fun _ _ ↦ inferInstance
  · -- Otherwise `M` is realised in its collar extension, which is `M` itself when `M` is compact.
    have := (𝓡∂ 1).secondCountableTopology
    obtain ⟨ρ, hρ⟩ := c.exists_isSeamDefiningFunction_extension
    have hempty (hMc : CompactSpace M) : IsEmpty ((𝓡∂ (n + 1)).boundary M) :=
      not_nonempty_iff.1 fun h ↦ hM ⟨hMc, h⟩
    refine exists_isSmoothEmbedding_regularDomain_of_isSeamDefiningFunction hρ
      (fun hMc ↦ ?_) fun hMc _ ↦ ?_
    · have := hempty hMc
      infer_instance
    · have := hempty hMc
      have h := CollarExtension.range_inl_union_range_inr (n := n) (M := M)
      rw [range_eq_empty CollarExtension.inr, union_empty] at h
      exact connectedSpace_iff_univ.2
        (h ▸ isConnected_range CollarExtension.isClosedEmbedding_inl.continuous)

end TauCeti
