/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.MappingCone
public import TauCeti.Algebra.Homology.Hypercube.Transfer
import TauCeti.Order.Interval.Finset.Basic

/-!
# Transferring a hypercube commutes with taking its faces

Let `H` be a hypercube of chain complexes in the directions `ι`, with vertex complexes contracted
by special contractions `c S` onto complexes `(N S, dN S)`, and fix a direction `a`. The two faces
of `H` in the direction `a` (`TauCeti.ChainHypercube.faceZero`, `TauCeti.ChainHypercube.faceOne`)
are hypercubes in the other directions, whose vertex complexes are vertex complexes of `H`, so they
can be transferred along the same contractions. This file shows that the result is the
corresponding face of the transferred hypercube `TauCeti.ChainHypercube.transfer`
(`TauCeti.ChainHypercube.transfer_faceZero`, `TauCeti.ChainHypercube.transfer_faceOne`).

The transfer replaces the arrow from `S` to `T` by a sum over the strictly increasing paths of the
cube from `S` to `T` (`TauCeti.ChainHypercube.transferSeries_eq_sum_chainComp`). Every vertex
between two vertices of a face lies in that face, so these paths stay in the face, and the
perturbation series of a face is the restriction of that of `H`
(`TauCeti.ChainHypercube.transferSeries_faceZero`,
`TauCeti.ChainHypercube.transferSeries_faceOne`). The same holds for the inclusion, the
projection and the homotopy exhibiting the transferred hypercube as a deformation retract
(`TauCeti.ChainHypercube.arrow_transferIncl_faceZero` and its companions): on each face, the
deformation retraction of `H` onto its transfer restricts to that of the face onto its transfer.
Only the face map, which collects the arrows crossing the direction `a`, sees paths leaving the
`0`-face, and its arrows are the transferred arrows of `H` from the `0`-face to the `1`-face
(`TauCeti.ChainHypercube.arrow_faceMap_transfer`).

For the surgery hypercube of a link, the faces in the direction of a component are the surgery
hypercubes of the sublink without it. So transferring the hypercube of the whole link along
contractions of its vertices also transfers the hypercubes of all its sublinks, and splitting the
transferred total complex along a component, as a mapping cone
(`TauCeti.ChainHypercube.total_eq_symm_comp_mappingCone_comp`), compares it with the transferred
hypercubes of the sublinks.

## Main results

* `TauCeti.ChainHypercube.transferSeries_eq_of_ordConnected`,
  `TauCeti.ChainHypercube.arrow_transfer_eq_of_ordConnected` and its analogues for the inclusion,
  the projection and the homotopy: transferring a hypercube whose vertices are the image of an order
  embedding of cubes with order-connected range restricts the transfer of `H`.
* `TauCeti.ChainHypercube.transferSeries_faceZero`,
  `TauCeti.ChainHypercube.transferSeries_faceOne`: the perturbation series of a face is the
  restriction of the perturbation series of `H`.
* `TauCeti.ChainHypercube.transfer_faceZero`, `TauCeti.ChainHypercube.transfer_faceOne`:
  transferring a face gives the face of the transferred hypercube.
* `TauCeti.ChainHypercube.arrow_faceMap_transfer`: the face map of the transferred hypercube.
* `TauCeti.ChainHypercube.arrow_transferIncl_faceZero`,
  `TauCeti.ChainHypercube.arrow_transferProj_faceZero`,
  `TauCeti.ChainHypercube.arrow_transferHomotopy_faceZero` and their analogues for the `1`-face:
  the inclusion, the projection and the homotopy of the transfer of a face are the restrictions
  of those of the transfer of `H`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes, their faces and homological perturbation).
-/

public section

open Finset Function

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
  {C N : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (N S)] [∀ S, Module R (N S)]
  (H : ChainHypercube R C) {dN : ∀ S, Module.End R (N S)}
  (c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S))

/-! ### Restricting the transfer along an embedding of cubes

Let `H'` be a hypercube in the directions `κ` whose vertices are vertices `e S` of `H`, for an order
embedding `e` of cubes with order-connected image, with the arrows of `H` between them. The
strictly increasing paths of the cube of `ι` between two vertices in the image of `e` stay in that
image, so transferring `H'` along contractions that agree with those of `H` restricts the transfer
of `H`. -/

section Embedding

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Finset κ ↪o Finset ι)
  (he : (Set.range e).OrdConnected) (H' : ChainHypercube R fun S ↦ C (e S))
  (hD : ∀ S T, H'.arrow S T = H.arrow (e S) (e T))

include he hD

/-- **Restriction of the perturbation series.** If the vertices of `H'` are contracted with the
homotopies of the contractions of the corresponding vertices of `H`, the perturbation series of
`H'` is the restriction of that of `H`. -/
theorem transferSeries_eq_of_ordConnected {dN' : ∀ S, Module.End R (N (e S))}
    (c' : ∀ S, LinearSpecialContraction (H'.arrow S S) (dN' S))
    (hh : ∀ S, (c' S).homotopy = (c (e S)).homotopy) (S T : Finset κ) :
    H'.transferSeries c' S T = H.transferSeries c (e S) (e T) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hST : S = T
    · subst hST
      simp
    · rw [H'.transferSeries_eq_sub_sum c' hST,
        H.transferSeries_eq_sub_sum c (e.injective.ne hST), hD,
        ← e.map_Ioo he, sum_map]
      refine congrArg _ (sum_congr rfl fun U hU ↦ ?_)
      rw [hD, hh, ih U (mem_Ioo.1 hU).2, RelEmbedding.coe_toEmbedding]

variable (c' : ∀ S, LinearSpecialContraction (H'.arrow S S) (dN (e S)))
  (hh : ∀ S, (c' S).homotopy = (c (e S)).homotopy)

include hh

/-- **Restriction of the transfer.** If the vertices of `H'` are contracted with the contractions
of the corresponding vertices of `H`, the transfer of `H'` has the arrows of the transfer of `H`
between them. -/
theorem arrow_transfer_eq_of_ordConnected (hi : ∀ S, (c' S).incl = (c (e S)).incl)
    (hp : ∀ S, (c' S).proj = (c (e S)).proj) (S T : Finset κ) :
    (H'.transfer c').arrow S T = (H.transfer c).arrow (e S) (e T) := by
  by_cases hST : S = T
  · subst hST
    rw [arrow_transfer_self, arrow_transfer_self]
  · rw [arrow_transfer_of_ne _ _ hST, H.transferSeries_eq_of_ordConnected c e he H' hD c' hh, hi,
      hp, arrow_transfer_of_ne _ _ (e.injective.ne hST)]

/-- The inclusion of the transfer of `H'` restricts the inclusion of the transfer of `H`. -/
theorem arrow_transferIncl_eq_of_ordConnected (hi : ∀ S, (c' S).incl = (c (e S)).incl)
    (S T : Finset κ) :
    (H'.transferIncl c').arrow S T = (H.transferIncl c).arrow (e S) (e T) := by
  by_cases hST : S = T
  · subst hST
    rw [arrow_transferIncl_self, arrow_transferIncl_self, hi]
  · rw [arrow_transferIncl_of_ne _ _ hST, H.transferSeries_eq_of_ordConnected c e he H' hD c' hh,
      hh, hi, arrow_transferIncl_of_ne _ _ (e.injective.ne hST)]

/-- The projection onto the transfer of `H'` restricts the projection onto the transfer of `H`. -/
theorem arrow_transferProj_eq_of_ordConnected (hp : ∀ S, (c' S).proj = (c (e S)).proj)
    (S T : Finset κ) :
    (H'.transferProj c').arrow S T = (H.transferProj c).arrow (e S) (e T) := by
  by_cases hST : S = T
  · subst hST
    rw [arrow_transferProj_self, arrow_transferProj_self, hp]
  · rw [arrow_transferProj_of_ne _ _ hST, H.transferSeries_eq_of_ordConnected c e he H' hD c' hh,
      hh, hp, arrow_transferProj_of_ne _ _ (e.injective.ne hST)]

/-- The homotopy of the transfer of `H'` restricts the homotopy of the transfer of `H`. -/
theorem arrow_transferHomotopy_eq_of_ordConnected (S T : Finset κ) :
    (H'.transferHomotopy c').arrow S T = (H.transferHomotopy c).arrow (e S) (e T) := by
  by_cases hST : S = T
  · subst hST
    rw [arrow_transferHomotopy_self, arrow_transferHomotopy_self, hh]
  · rw [arrow_transferHomotopy_of_ne _ _ hST,
      H.transferSeries_eq_of_ordConnected c e he H' hD c' hh, hh, hh,
      arrow_transferHomotopy_of_ne _ _ (e.injective.ne hST)]

end Embedding

variable (a : ι)

/-! ### The contractions of the vertices of the faces -/

/-- The contractions `c ↑S` of the vertex complexes of `H`, as contractions of the vertex complexes
of the `0`-face of `H` in the direction `a`. -/
def faceZeroContraction (S : Finset {b // b ≠ a}) :
    LinearSpecialContraction ((H.faceZero a).arrow S S) (dN (S.map (Embedding.subtype _))) :=
  (c _).copy _ _ _ (H.arrow_faceZero a S S).symm rfl rfl rfl rfl

@[simp]
theorem faceZeroContraction_incl (S : Finset {b // b ≠ a}) :
    (H.faceZeroContraction c a S).incl = (c (S.map (Embedding.subtype _))).incl :=
  LinearSpecialContraction.copy_incl ..

@[simp]
theorem faceZeroContraction_proj (S : Finset {b // b ≠ a}) :
    (H.faceZeroContraction c a S).proj = (c (S.map (Embedding.subtype _))).proj :=
  LinearSpecialContraction.copy_proj ..

@[simp]
theorem faceZeroContraction_homotopy (S : Finset {b // b ≠ a}) :
    (H.faceZeroContraction c a S).homotopy = (c (S.map (Embedding.subtype _))).homotopy :=
  LinearSpecialContraction.copy_homotopy ..

/-- The contractions `c (a ↑S)` of the vertex complexes of `H`, as contractions of the vertex
complexes of the `1`-face of `H` in the direction `a`. -/
def faceOneContraction (S : Finset {b // b ≠ a}) :
    LinearSpecialContraction ((H.faceOne a).arrow S S)
      (dN (insert a (S.map (Embedding.subtype _)))) :=
  (c _).copy _ _ _ (H.arrow_faceOne a S S).symm rfl rfl rfl rfl

@[simp]
theorem faceOneContraction_incl (S : Finset {b // b ≠ a}) :
    (H.faceOneContraction c a S).incl = (c (insert a (S.map (Embedding.subtype _)))).incl :=
  LinearSpecialContraction.copy_incl ..

@[simp]
theorem faceOneContraction_proj (S : Finset {b // b ≠ a}) :
    (H.faceOneContraction c a S).proj = (c (insert a (S.map (Embedding.subtype _)))).proj :=
  LinearSpecialContraction.copy_proj ..

@[simp]
theorem faceOneContraction_homotopy (S : Finset {b // b ≠ a}) :
    (H.faceOneContraction c a S).homotopy =
      (c (insert a (S.map (Embedding.subtype _)))).homotopy :=
  LinearSpecialContraction.copy_homotopy ..

/-! ### The faces of the transferred hypercube -/

/-- **The perturbation series of the `0`-face** of `H` in the direction `a`, transferred along the
contractions of its vertices, is the restriction of the perturbation series of `H`. -/
@[simp]
theorem transferSeries_faceZero (S T : Finset {b // b ≠ a}) :
    (H.faceZero a).transferSeries (H.faceZeroContraction c a) S T =
      H.transferSeries c (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) :=
  H.transferSeries_eq_of_ordConnected c _ (ordConnected_range_mapEmbedding_subtype_ne a) _
    (H.arrow_faceZero a) _ (H.faceZeroContraction_homotopy c a) S T

/-- **The perturbation series of the `1`-face** of `H` in the direction `a`, transferred along the
contractions of its vertices, is the restriction of the perturbation series of `H`. -/
@[simp]
theorem transferSeries_faceOne (S T : Finset {b // b ≠ a}) :
    (H.faceOne a).transferSeries (H.faceOneContraction c a) S T =
      H.transferSeries c (insert a (S.map (Embedding.subtype _)))
        (insert a (T.map (Embedding.subtype _))) :=
  H.transferSeries_eq_of_ordConnected c _ (ordConnected_range_insertMapSubtypeNeOrderEmbedding a) _
    (H.arrow_faceOne a) _ (H.faceOneContraction_homotopy c a) S T

/-- **Transferring the `0`-face gives the `0`-face of the transfer.** The `0`-face of `H` in the
direction `a`, transferred along the contractions of its vertices, is the `0`-face of the
transferred hypercube. -/
theorem transfer_faceZero :
    (H.faceZero a).transfer (H.faceZeroContraction c a) = (H.transfer c).faceZero a := by
  ext S T : 3
  rw [arrow_faceZero]
  exact H.arrow_transfer_eq_of_ordConnected c _ (ordConnected_range_mapEmbedding_subtype_ne a) _
    (H.arrow_faceZero a) _ (H.faceZeroContraction_homotopy c a) (H.faceZeroContraction_incl c a)
    (H.faceZeroContraction_proj c a) S T

/-- **Transferring the `1`-face gives the `1`-face of the transfer.** The `1`-face of `H` in the
direction `a`, transferred along the contractions of its vertices, is the `1`-face of the
transferred hypercube. -/
theorem transfer_faceOne :
    (H.faceOne a).transfer (H.faceOneContraction c a) =
      (H.transfer c).faceOne a := by
  ext S T : 3
  rw [arrow_faceOne]
  exact H.arrow_transfer_eq_of_ordConnected c _
    (ordConnected_range_insertMapSubtypeNeOrderEmbedding a) _ (H.arrow_faceOne a) _
    (H.faceOneContraction_homotopy c a) (H.faceOneContraction_incl c a)
    (H.faceOneContraction_proj c a) S T

/-- **The face map of the transferred hypercube** in the direction `a` has the arrows
`p X_{↑S, a ↑T} i` of the transfer of `H` from the `0`-face to the `1`-face. Unlike the arrows
within a face, these sum over paths of the cube that cross the direction `a`. -/
theorem arrow_faceMap_transfer (S T : Finset {b // b ≠ a}) :
    ((H.transfer c).faceMap a).arrow S T =
      (c (insert a (T.map (Embedding.subtype _)))).proj ∘ₗ
        H.transferSeries c (S.map (Embedding.subtype _)) (insert a (T.map (Embedding.subtype _))) ∘ₗ
          (c (S.map (Embedding.subtype _))).incl := by
  rw [arrow_faceMap]
  exact arrow_transfer_of_ne _ _ ((subtypeNeSumEquiv a).injective.ne Sum.inl_ne_inr)

/-! ### The deformation retraction on the faces -/

/-- On the `0`-face, the inclusion of the transfer of the face is the restriction of the
inclusion of the transfer of `H`. -/
@[simp]
theorem arrow_transferIncl_faceZero (S T : Finset {b // b ≠ a}) :
    ((H.faceZero a).transferIncl (H.faceZeroContraction c a)).arrow S T =
      (H.transferIncl c).arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) :=
  H.arrow_transferIncl_eq_of_ordConnected c _ (ordConnected_range_mapEmbedding_subtype_ne a) _
    (H.arrow_faceZero a) _ (H.faceZeroContraction_homotopy c a) (H.faceZeroContraction_incl c a)
    S T

/-- On the `0`-face, the projection onto the transfer of the face is the restriction of the
projection onto the transfer of `H`. -/
@[simp]
theorem arrow_transferProj_faceZero (S T : Finset {b // b ≠ a}) :
    ((H.faceZero a).transferProj (H.faceZeroContraction c a)).arrow S T =
      (H.transferProj c).arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) :=
  H.arrow_transferProj_eq_of_ordConnected c _ (ordConnected_range_mapEmbedding_subtype_ne a) _
    (H.arrow_faceZero a) _ (H.faceZeroContraction_homotopy c a) (H.faceZeroContraction_proj c a)
    S T

/-- On the `0`-face, the homotopy of the transfer of the face is the restriction of the homotopy
of the transfer of `H`. -/
@[simp]
theorem arrow_transferHomotopy_faceZero (S T : Finset {b // b ≠ a}) :
    ((H.faceZero a).transferHomotopy (H.faceZeroContraction c a)).arrow S T =
      (H.transferHomotopy c).arrow (S.map (Embedding.subtype _)) (T.map (Embedding.subtype _)) :=
  H.arrow_transferHomotopy_eq_of_ordConnected c _ (ordConnected_range_mapEmbedding_subtype_ne a) _
    (H.arrow_faceZero a) _ (H.faceZeroContraction_homotopy c a) S T

/-- On the `1`-face, the inclusion of the transfer of the face is the restriction of the
inclusion of the transfer of `H`. -/
@[simp]
theorem arrow_transferIncl_faceOne (S T : Finset {b // b ≠ a}) :
    ((H.faceOne a).transferIncl (H.faceOneContraction c a)).arrow S T =
      (H.transferIncl c).arrow (insert a (S.map (Embedding.subtype _)))
        (insert a (T.map (Embedding.subtype _))) :=
  H.arrow_transferIncl_eq_of_ordConnected c _
    (ordConnected_range_insertMapSubtypeNeOrderEmbedding a) _ (H.arrow_faceOne a) _
    (H.faceOneContraction_homotopy c a) (H.faceOneContraction_incl c a) S T

/-- On the `1`-face, the projection onto the transfer of the face is the restriction of the
projection onto the transfer of `H`. -/
@[simp]
theorem arrow_transferProj_faceOne (S T : Finset {b // b ≠ a}) :
    ((H.faceOne a).transferProj (H.faceOneContraction c a)).arrow S T =
      (H.transferProj c).arrow (insert a (S.map (Embedding.subtype _)))
        (insert a (T.map (Embedding.subtype _))) :=
  H.arrow_transferProj_eq_of_ordConnected c _
    (ordConnected_range_insertMapSubtypeNeOrderEmbedding a) _ (H.arrow_faceOne a) _
    (H.faceOneContraction_homotopy c a) (H.faceOneContraction_proj c a) S T

/-- On the `1`-face, the homotopy of the transfer of the face is the restriction of the homotopy
of the transfer of `H`. -/
@[simp]
theorem arrow_transferHomotopy_faceOne (S T : Finset {b // b ≠ a}) :
    ((H.faceOne a).transferHomotopy (H.faceOneContraction c a)).arrow S T =
      (H.transferHomotopy c).arrow (insert a (S.map (Embedding.subtype _)))
        (insert a (T.map (Embedding.subtype _))) :=
  H.arrow_transferHomotopy_eq_of_ordConnected c _
    (ordConnected_range_insertMapSubtypeNeOrderEmbedding a) _ (H.arrow_faceOne a) _
    (H.faceOneContraction_homotopy c a) S T

end TauCeti.ChainHypercube
