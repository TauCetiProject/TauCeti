/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

/-!
# Codimension-zero embeddings are locally flat

In codimension zero, local flatness is openness of the embedding
(`TauCeti.IsLocallyFlat.isOpenEmbedding`, and `Topology.IsOpenEmbedding.isLocallyFlat` over a
space charted on the tangential model). Invariance of domain makes every continuous injection
between topological manifolds without boundary, charted on real normed spaces of the same finite
dimension, an open embedding (`Continuous.isOpenEmbedding_of_injective`), hence locally flat with
a trivial complementary model.

This applies to PL embeddings between PL manifolds without boundary charted on such spaces, since
a PL map (`TauCeti.IsPLMap`) is continuous (`TauCeti.IsPLMap.continuous`). It is the
codimension-zero case of the PL criterion for local flatness by codimension (Rourke–Sanderson,
Chapter 3), stated here directly as local flatness rather than through the link pairs of the
image. Its one-dimensional counterpart, where the source is a curve, is
`TauCeti.IsLocallyFlat.of_isPLMap`.

## Main results

* `Continuous.isLocallyFlat_of_injective`: a continuous injection between boundaryless
  manifolds charted on real normed spaces of the same finite dimension is locally flat in
  codimension zero.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 3 (local flatness of PL embeddings).
* A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain).
-/

public section

open Function Module TauCeti

variable {E G F' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace F'] [Zero F'] [Subsingleton F']
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E N] [ChartedSpace G M] {f : N → M}

/-- **Codimension-zero embeddings are locally flat.** Let `N` and `M` be topological manifolds
without boundary, charted on real normed spaces `E` and `G` of the same finite dimension. A
continuous injection `f : N → M` is locally flat with tangential model `G` and a trivial
complementary model `F'`, by invariance of domain. For PL manifolds without boundary charted on
such spaces this covers every PL embedding of codimension zero, since a PL map is continuous
(`TauCeti.IsPLMap.continuous`). -/
theorem Continuous.isLocallyFlat_of_injective (hf : Continuous f) (hinj : Injective f)
    (hEG : finrank ℝ E = finrank ℝ G) : IsLocallyFlat G F' f :=
  (hf.isOpenEmbedding_of_injective hinj hEG).isLocallyFlat
