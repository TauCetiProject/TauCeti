/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

/-!
# Locally flat embeddings in codimension zero

In codimension zero, local flatness is openness of the embedding
(`TauCeti.isLocallyFlat_iff_isOpenEmbedding`, for an ambient space charted on the split model
`F × F'`). This file states the same for an ambient space charted on the tangential model `F`
itself, and combines it with invariance of domain: a continuous injection between topological
manifolds without boundary, charted on real normed spaces of the same finite dimension, is an
open embedding (`Continuous.isOpenEmbedding_of_injective`), hence locally flat with a trivial
complementary model.

In particular every PL embedding of codimension zero is locally flat: a PL map
(`TauCeti.IsPLMap`) is continuous (`TauCeti.IsPLMap.continuous`), and no piecewise-linear
structure is needed beyond that. This is the codimension-zero case of the PL criterion for local
flatness by codimension (Rourke–Sanderson, Chapter 3). Its
one-dimensional counterpart, where the source is a curve, is `TauCeti.IsLocallyFlat.of_isPLMap`.

## Main results

* `Topology.IsOpenEmbedding.isLocallyFlat`: an open embedding into a space charted on `F` is
  locally flat with tangential model `F` and any trivial complementary model.
* `Continuous.isLocallyFlat_of_injective`: a continuous injection between boundaryless
  manifolds of the same finite dimension is locally flat in codimension zero.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 3 (local flatness of PL embeddings).
* A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain).
-/

public section

open Function Module Set TauCeti

variable {F F' M N : Type*} [TopologicalSpace F] [TopologicalSpace F'] [Zero F'] [Subsingleton F']
  [TopologicalSpace M] [TopologicalSpace N] {f : N → M}

/-- **Open embeddings are locally flat in codimension zero.** An open embedding into a space
charted on `F` is locally flat with tangential model `F` and a trivial complementary model `F'`:
the charts of the ambient space, restricted to the image, are slice charts once `F` is identified
with `F × F'`. -/
theorem Topology.IsOpenEmbedding.isLocallyFlat [ChartedSpace F M] (h : IsOpenEmbedding f) :
    IsLocallyFlat F F' f := by
  let : Unique F' := uniqueOfSubsingleton 0
  have hslice := (isSliceEmbedding_univ_of_isOpenEmbedding h).transHomeomorph
    (Homeomorph.prodUnique F F').symm
  rw [image_univ_of_surjective (Homeomorph.surjective _)] at hslice
  rwa [isLocallyFlat_iff_isSliceEmbedding, show ({0} : Set F') = univ from
    eq_univ_of_forall fun _ => Subsingleton.elim _ _, univ_prod_univ]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace E N] [ChartedSpace G M]

/-- **Codimension-zero embeddings are locally flat.** Let `N` and `M` be topological manifolds
without boundary, charted on real normed spaces `E` and `G` of the same finite dimension. A
continuous injection `f : N → M` is locally flat with tangential model `G` and a trivial
complementary model `F'`, by invariance of domain. This covers every PL embedding of codimension
zero, since a PL map is continuous (`TauCeti.IsPLMap.continuous`). -/
theorem Continuous.isLocallyFlat_of_injective (hf : Continuous f) (hinj : Injective f)
    (hEG : finrank ℝ E = finrank ℝ G) : IsLocallyFlat G F' f :=
  (hf.isOpenEmbedding_of_injective hinj hEG).isLocallyFlat
