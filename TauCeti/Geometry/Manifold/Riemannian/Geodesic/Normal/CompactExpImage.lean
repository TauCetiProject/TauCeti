/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Compact images of tangent discs under the Riemannian exponential

The tangent vectors of bounded norm over a compact set of base points form a compact set in the
bundle. If the set is contained in the domain of the exponential map, its image is compact.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The exponential image of a closed tangent disc over a compact base set is compact whenever
the disc lies in the domain of the exponential map. -/
theorem _root_.IsCompact.isCompact_riemannianExp_image_tangentDisc {K : Set M}
    (hK : IsCompact K) {r : ℝ}
    (hdom : ∀ p ∈ K, ∀ v : TangentSpace I p, ‖v‖ ≤ r → v ∈ expDomain I M p) :
    IsCompact ((fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) ''
      {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.snd‖ ≤ r}) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun p : M ↦ TangentSpace I p)
  exact (hK.norm_le_bundle (F := E) (E := (TangentSpace I : M → Type _)) r).image_of_continuousOn
    ((continuousOn_riemannianExp_tangentBundle (I := I) (M := M)).mono fun z hz ↦
      hdom z.proj hz.1 z.snd hz.2)

end TauCeti.Manifold
