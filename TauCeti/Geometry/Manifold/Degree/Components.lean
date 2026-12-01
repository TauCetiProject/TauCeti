/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Degree over the connected components of the source

The degree of a proper smooth map between boundaryless manifolds, with connected target, is the
sum of the degrees on the pieces of any disjoint open partition of the source
(`TauCeti.degree_eq_finsum_of_iSup_eq_top`), in particular on its connected components
(`TauCeti.degree_eq_finsum_connectedComponents`), with their restricted orientations.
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
is the sum of the degrees on the pieces of any disjoint open partition of the source, with their
restricted orientations. Each piece is closed, its complement being the union of the others, so
the restriction of `f` to it is proper. -/
theorem degree_eq_finsum_of_iSup_eq_top
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] {k : ℕ} {κ : Type*}
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    (U : κ → Opens M) (hdisj : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hfp : IsProperMap f) :
    degree o o' f = ∑ᶠ i, degree (o.restrict (U i)) o' (f ∘ (Subtype.val : U i → M)) := by
  let : SigmaCompactSpace M := hfp.sigmaCompactSpace
  have hdim := o.card_eq.symm.trans o'.card_eq
  obtain ⟨y, hy⟩ := (dense_isRegularValue hdim (hf.mdifferentiable (by simp))).nonempty
  rw [degree_eq_degreeAtRegularValue o o' hf hfp hy]
  refine (degreeAtRegularValue_eq_finsum_of_iSup_eq_top o o' U hdisj hU
    (hy.finite_preimage_of_isProperMap hdim hfp)).trans ?_
  apply finsum_congr
  intro i
  -- A point outside `U i` lies in some other piece, which is an open set missing `U i`.
  have hclosed : IsClosed (U i : Set M) := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2
    fun x hx ↦ by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)
      have hji : j ≠ i := fun h ↦ hx (h ▸ hj)
      exact Filter.mem_of_superset ((U j).isOpen.mem_nhds hj)
        fun z hz hzi ↦ Set.disjoint_left.1 (Opens.coe_disjoint.2 (hdisj hji)) hz hzi
  have hlocal : IsLocalDiffeomorph I I ∞ (Subtype.val : U i → M) :=
    isLocalDiffeomorph_subtype_val
  exact (degree_eq_degreeAtRegularValue (o.restrict (U i)) o' (hf.comp hlocal.contMDiff)
    (hfp.restrict hclosed) (hlocal.isRegularValue_comp (by simp) hy)).symm

/-- The degree of a proper smooth map between boundaryless manifolds, with connected target,
is the sum of the degrees on the connected components of the source, with their restricted
orientations. A manifold is locally path-connected
(`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`), so the local connectedness
instance, which `ConnectedComponents.opens` needs, can always be supplied. -/
theorem degree_eq_finsum_connectedComponents
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] [LocallyConnectedSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) (hfp : IsProperMap f) :
    degree o o' f = ∑ᶠ C : ConnectedComponents M,
      degree (o.restrict C.opens) o' (f ∘ (Subtype.val : C.opens → M)) :=
  degree_eq_finsum_of_iSup_eq_top o o' _ ConnectedComponents.pairwise_disjoint_opens
    ConnectedComponents.iSup_opens hf hfp

end TauCeti
