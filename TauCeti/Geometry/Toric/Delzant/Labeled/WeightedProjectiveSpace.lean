/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.SingleRelation
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace.Stabilizer

/-!
# The labels and vertex groups of a weighted projective space

The weighted projective space `ℙ(W) = (ℂ^ι ∖ 0) ⧸ ℂˣ`, for the weighted scaling
`c • z = (c ^ W k * z k)_k` (`TauCeti.WeightedProjectiveSpace`), is the toric orbifold of a
simplex. In Delzant's construction for a presentation whose normals `u k` generate the lattice `N`
with the single relation `∑ k, W k • u k = 0`, the facet `k` of the simplex corresponds to the
coordinate hyperplane `z k = 0`, and the vertex opposite to the facet `j` to the coordinate point
with `z k = 0` for every `k ≠ j`. Lerman and Tolman attach to such a toric orbifold a *labeled*
polytope: the label of a facet is the order of the isotropy group of a generic point over it, and
the normal `u j` is its label times the primitive normal. Over a vertex, the orbifold structure
group is the quotient of `N` by the normals of the facets through the vertex.

This file compares two quantities computed from the weights `W`, of greatest common divisor `1`:
the combinatorial data of any single-relation presentation, and the orders of the isotropy groups
of the weighted scaling `TauCeti.weightedScale W`.

* **Facet labels.** For normals `u` generating `N` with the single relation, `u j` is `m` times a
  primitive vector, where `m` is the order of the stabilizer of any `z` with `z j = 0` and all
  other coordinates nonzero (`TauCeti.exists_isPrimitive_eq_natCard_weightedScale_nsmul`). Both
  are the greatest common divisor `gcd {W k | k ≠ j}` of the other weights.
* **Orders of the vertex groups.** The quotient of `N` by the normals `u k`, `k ≠ j`, has as many
  elements as the stabilizer of a coordinate point with only `z j ≠ 0`
  (`TauCeti.natCard_quotient_span_image_compl_singleton_eq_natCard_weightedScale`). Both are `W j`.

The identification of `u` with the facet normals of the moment simplex of `ℙ(W)`, that is, of the
facet `k` with the coordinate hyperplane `z k = 0`, is the background described above and is not
proved here. Granting it, the label of each facet is the isotropy order along it and each vertex
group has the order of the isotropy at its coordinate point, so the finite stabilizers of `ℙ(W)`
are not erased by the labels. For `W = (1, 2, 2)` the normals `(-2, -2)`, `(1, 0)` and `(0, 1)` of
`ℤ²` have labels `2`, `1`, `1`, the isotropy orders along the three coordinate lines of
`ℙ(1, 2, 2)`, and the vertex quotients have orders `1`, `2`, `2`.

## Main results

* `TauCeti.exists_isPrimitive_eq_natCard_weightedScale_nsmul`: for a single-relation presentation
  with weights `W`, the multiplier of `u j` over a primitive vector is the isotropy order of
  `weightedScale W` along `z j = 0`.
* `TauCeti.natCard_quotient_span_image_compl_singleton_eq_natCard_weightedScale`: the quotient of
  `N` by the `u k`, `k ≠ j`, has as many elements as the stabilizer of `weightedScale W` at the
  coordinate point with only `z j ≠ 0`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 1
  and 9 (labeled polytopes, and weighted projective spaces as toric orbifolds).
-/

public section

namespace TauCeti

open Finset

variable {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N] {u : ι → N} {W : ι → ℕ}
  (hu : Function.Surjective (Fintype.linearCombination ℤ u))
  (hker : LinearMap.ker (Fintype.linearCombination ℤ u) = ℤ ∙ fun k ↦ (W k : ℤ))
include hu hker

/-- **The multiplier of a generator is an isotropy order.** For a single-relation presentation
with weights `W`, that is, normals `u` generating `N` with the single relation
`∑ k, W k • u k = 0`, weights of greatest common divisor `1`, and `gcd {W k | k ≠ j} ≠ 0`, the
multiplier of `u j` over a primitive vector is the isotropy order of `weightedScale W` along
`z j = 0`: `u j` is a primitive vector times the number of units of `ℂ` fixing a vector `z` with
`z j = 0` and all other coordinates nonzero. -/
theorem exists_isPrimitive_eq_natCard_weightedScale_nsmul (hW : univ.gcd W = 1) {j : ι}
    (hj : (univ.erase j).gcd W ≠ 0) {z : ι → ℂ} (hzj : z j = 0) (hz : ∀ k, k ≠ j → z k ≠ 0) :
    ∃ p : N, IsPrimitive p ∧ u j = Nat.card {c : ℂˣ // weightedScale W c z = z} • p := by
  rw [natCard_weightedScale_eq_self_of_apply_eq_zero W hzj hz]
  exact exists_isPrimitive_eq_gcd_nsmul hu hker hW j hj

omit [DecidableEq ι] in
/-- **The order of the quotient by the other generators is an isotropy order.** For a
single-relation presentation with weights `W`, that is, normals `u` generating `N` with the single
relation `∑ k, W k • u k = 0`, the quotient of `N` by the normals `u k`, `k ≠ j`, has as many
elements as there are units of `ℂ` fixing, under `weightedScale W`, a vector whose only nonzero
coordinate is `z j`. -/
theorem natCard_quotient_span_image_compl_singleton_eq_natCard_weightedScale {j : ι} {z : ι → ℂ}
    (hzj : z j ≠ 0) (hz : ∀ k, k ≠ j → z k = 0) :
    Nat.card (N ⧸ Submodule.span ℤ (u '' {j}ᶜ)) =
      Nat.card {c : ℂˣ // weightedScale W c z = z} := by
  rw [natCard_quotient_span_image_compl_singleton hu hker,
    natCard_weightedScale_eq_self_of_apply_ne_zero W hzj hz]

end TauCeti
