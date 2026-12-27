/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree
public import TauCeti.Combinatorics.CombinatorialMap.Opening.Distance
import TauCeti.Combinatorics.CombinatorialMap.Connectivity

/-!
# The opening of a pointed planar quadrangulation is a tree

Let `Q` be a finite quadrangulation with integer labels on its darts that are constant around each
vertex and change by exactly `1` along each edge. If the labels have only one local minimum `v`,
then the opening `TauCeti.CombinatorialMap.cvsOpening` of `Q` has one face
(`TauCeti.CombinatorialMap.faceCount_cvsOpening`) and the Euler characteristic of `Q`
(`TauCeti.CombinatorialMap.eulerChar_cvsOpening`). Hence it is a tree iff `Q` is planar.

This is the case for the distances to a vertex `v` of a connected bipartite quadrangulation, by
`TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`. The opening of a planar
quadrangulation labelled by these distances is a tree on the vertices other than `v`, with labels
that differ by at most `1` along its edges. This is the labelled tree that the
Cori–Vauquelin–Schaeffer bijection associates with the pointed quadrangulation.

## Main statements

If the labels have only one local minimum:

* `TauCeti.CombinatorialMap.isTree_cvsOpening_iff`: the opening is a tree iff the quadrangulation is
  planar.
* `TauCeti.CombinatorialMap.IsPlanar.isLabelledTreeMap_cvsOpening`,
  `TauCeti.CombinatorialMap.IsPlanar.isLabelledTreeMap_cvsOpening_distLabel`: the opening of a
  planar quadrangulation, with its shifted labels, is a labelled tree map.

## References

* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.3, Proposition 1 (the opening of a planar
  quadrangulation is a spanning tree of the vertices other than `v`, for the mirror image of the
  rule used here).
* G. Chapuy, M. Marcus and G. Schaeffer, *A bijection for rooted maps on orientable surfaces*, SIAM
  J. Discrete Math. 23 (2009), 1587–1611 (bipartite quadrangulations of any genus and labelled maps
  with one face).
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] {Q : CombinatorialMap D} {ℓ : D → ℤ}
  (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

section Pointed

variable {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v)

include hv

/-- **The opening of a pointed quadrangulation is a tree iff the quadrangulation is planar.** Here
`v` is the only local minimum of the labels. -/
theorem isTree_cvsOpening_iff : (Q.cvsOpening ℓ hQ hσ hα).IsTree ↔ Q.IsPlanar := by
  have hconn : Q.IsConnected := by
    refine isConnected_of_forall_exists_apply_α_lt (v := v) hσ fun x hx ↦ ?_
    obtain ⟨y, hyx, hy⟩ := not_isLocalMinVertex_iff.1 (mt (hv _) hx)
    rw [notMem_openingDarts_iff Q ℓ hα] at hy
    exact ⟨y, hyx, by omega⟩
  simp only [isTree_iff, isPlanar_iff, isConnected_cvsOpening hQ hσ hα hv, hconn,
    eulerChar_cvsOpening, faceCount_cvsOpening hQ hσ hα hv, and_true]

/-- **The opening of a pointed planar quadrangulation is a labelled tree map.** Here `v` is the only
local minimum of the labels, and the labels of the opening are shifted to have the value `0` at a
given root `r`. -/
theorem IsPlanar.isLabelledTreeMap_cvsOpening (hP : Q.IsPlanar) (r : {x // x ∈ openingDarts Q ℓ}) :
    (Q.cvsOpening ℓ hQ hσ hα).IsLabelledTreeMap
      (fun x ↦ cvsOpeningLabel Q ℓ x - cvsOpeningLabel Q ℓ r) r where
  isTree := (isTree_cvsOpening_iff hQ hσ hα hv).2 hP
  apply_σ x := by rw [cvsOpeningLabel_σ]
  abs_apply_α_sub_le_one x := by
    simpa using abs_cvsOpeningLabel_α_sub_le_one Q ℓ hQ hσ hα x
  apply_root := sub_self _

end Pointed

omit hQ hσ hα in
/-- **A pointed planar quadrangulation opens to a labelled tree map.** Label the darts of a planar
quadrangulation by the distances to a vertex `v`. The opening is a tree map, and its labels, shifted
to have the value `0` at a given root `r`, differ by at most `1` along its edges. By
`TauCeti.CombinatorialMap.cvsOpeningVertexEquiv` and
`TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`, its vertices are the vertices
of the quadrangulation other than `v`. -/
theorem IsPlanar.isLabelledTreeMap_cvsOpening_distLabel (hP : Q.IsPlanar) (hQ : Q.IsQuadrangulation)
    (v : Q.Vertex) (r : {x // x ∈ openingDarts Q (Q.distLabel v)}) :
    (Q.cvsOpening (Q.distLabel v) hQ (Q.distLabel_σ v)
      (hP.isConnected.abs_distLabel_α_sub
        (hP.isBipartite_of_isQuadrangulation hQ) v)).IsLabelledTreeMap
      (fun x ↦ cvsOpeningLabel Q (Q.distLabel v) x - cvsOpeningLabel Q (Q.distLabel v) r) r :=
  hP.isLabelledTreeMap_cvsOpening hQ _ _ (fun _ ↦
    (hP.isBipartite_of_isQuadrangulation hQ).isLocalMinVertex_distLabel_iff.1) r

end CombinatorialMap

end TauCeti
