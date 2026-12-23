/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Inclusion
public import TauCeti.Topology.ComplexProjectiveSpace.Grassmannian
public import TauCeti.Topology.Grassmannian.Infinite.Connectivity

/-!
# Connectivity of the stages `CPᴺ → CP∞`

The infinite complex projective space `CP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℂ 1`, the colimit in `TopCat` of the finite projective spaces along
the inclusions `CPⁿ ⊆ CPⁿ⁺¹`, with its final topology. The stage `CPᴺ → CP∞`
(`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`) is `(2N + 1)`-connected
(`TauCeti.ComplexProjectiveSpace.isNConnected_toInfiniteGrassmannian`). Indeed the inclusion
`CPᵐ → CPᵐ⁺¹` is the inclusion of the `(2m + 1)`-skeleton, hence `(2m + 1)`-connected
(`TauCeti.ComplexProjectiveSpace.isNConnected_inclusion`), and in a sequential colimit of `T1`
spaces along closed embeddings every compact set lies in a finite stage, so the stage `N` is as
connected as the maps after it (`TauCeti.infiniteGrassmannian.isNConnected_cocone_ι_app_comp`).

This is the input for computing the cohomology of `CP∞` from that of the finite stages.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.isNConnected_toInfiniteGrassmannian`: the stage `CPᴺ → CP∞` is
  `(2N + 1)`-connected.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12 and Proposition 4.13.
-/

public section

noncomputable section

namespace TauCeti.ComplexProjectiveSpace

/-- **The stage `CPᴺ → CP∞` is `(2N + 1)`-connected.** The finite Grassmannians
`Gr₁(ℂᵐ⁺¹) ≅ CPᵐ` form a sequence along the inclusions of skeleta, which are `(2m + 1)`-connected,
and `CP∞` is its colimit along closed embeddings. -/
theorem isNConnected_toInfiniteGrassmannian (N : ℕ) :
    (toInfiniteGrassmannian N).IsNConnected (2 * N + 1) := by
  -- The stage `CPᴺ → CP∞` is the stage `Gr₁(ℂᴺ⁺¹) → CP∞` after the homeomorphism.
  have heq : toInfiniteGrassmannian N = ((infiniteGrassmannian.cocone ℂ 1).ι.app (N + 1)).hom.comp
      (homeomorphFiniteGrassmannian N).toContinuousMap :=
    ContinuousMap.ext fun p ↦ (toInfiniteGrassmannian_apply N p).trans
      (infiniteGrassmannian.cocone_ι_app_apply 1 (N + 1) _).symm
  rw [heq]
  exact infiniteGrassmannian.isNConnected_cocone_ι_app_comp homeomorphFiniteGrassmannian inclusion
    homeomorphFiniteGrassmannian_inclusion fun m hm ↦ (isNConnected_inclusion m).mono (by omega)

end TauCeti.ComplexProjectiveSpace
