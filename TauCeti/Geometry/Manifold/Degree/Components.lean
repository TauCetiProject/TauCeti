/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Degree over the connected components of the source

The degree of a proper smooth map between boundaryless manifolds, with connected target, is the
sum of the degrees on the connected components of the source, with their restricted orientations.
Only finitely many components meet a regular fibre. The underlying additivity of the signed count
over a disjoint open partition is `TauCeti.degreeAtRegularValue_eq_finsum_of_iSup_eq_top` in
`TauCeti.Geometry.Manifold.Degree.Basic`.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

open Manifold.Orientation

/-- The degree of a proper smooth map between boundaryless manifolds, with connected target,
is the sum of the degrees on the connected components of the source, with their restricted
orientations. A manifold is locally path-connected
(`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`), so the local connectedness
instance can always be supplied. -/
theorem degree_eq_finsum_connectedComponents
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] [LocallyConnectedSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) (hfp : IsProperMap f) :
    degree o o' f = ∑ᶠ C : ConnectedComponents M,
      degree (o.restrict C.opens) o' (f ∘ (Subtype.val : C.opens → M)) := by
  let : SigmaCompactSpace M := hfp.sigmaCompactSpace
  have hdim := o.card_eq.symm.trans o'.card_eq
  obtain ⟨y, hy⟩ := (dense_isRegularValue hdim (hf.mdifferentiable (by simp))).nonempty
  rw [degree_eq_degreeAtRegularValue o o' hf hfp hy]
  refine (degreeAtRegularValue_eq_finsum_of_iSup_eq_top o o' _
    ConnectedComponents.pairwise_disjoint_opens ConnectedComponents.iSup_opens
    (hy.finite_preimage_of_isProperMap hdim hfp)).trans ?_
  apply finsum_congr
  intro C
  have hlocal : IsLocalDiffeomorph I I ∞ (Subtype.val : C.opens → M) :=
    isLocalDiffeomorph_subtype_val
  have hsmooth := hf.comp hlocal.contMDiff
  exact (degree_eq_degreeAtRegularValue (o.restrict C.opens) o' hsmooth
    (hfp.restrict (ConnectedComponents.isClopen_opens C).isClosed)
    (hlocal.isRegularValue_comp (by simp) hy)).symm

end TauCeti
