/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Twist

/-!
# Twisting pairings of cubical chains by multiplicative weights

A continuous map `f : X × Y → Z` gives a pairing `(a, b) ↦ f_* (a × b)` of the cubical chains of
`X` and `Y` (`TauCeti.cubicalChainSumPairing`). Let `u`, `v` and `w` be weights on `X`, `Y` and `Z`
with `w (f (x, y)) = u x * v y`. Since the origin of a product cube is the pair of the origins, the
twist by `w` (`TauCeti.cubicalChainSumTwist`) of the pairing of two chains is the pairing of their
twists by `u` and `v`.

The composition maps of a twisting chain system and the left and right actions of the chain algebra
of a monoid are pairings of this form.

## Main results

* `TauCeti.cubicalChainSumTwist_cubicalChainSumPairing`: the twist by multiplicative weights is
  compatible with pairings.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type*} [CommRing R]

/-- **The twist by multiplicative weights is compatible with pairings**: if
`w (f (x, y)) = u x * v y`, the twist by `w` of the pairing `f_* (a × b)` is the pairing of the
twists of `a` by `u` and of `b` by `v`. -/
theorem cubicalChainSumTwist_cubicalChainSumPairing (f : C(X × Y, Z)) {w : Z → R} {u : X → R}
    {v : Y → R} (h : ∀ x y, w (f (x, y)) = u x * v y) (a : normalizedCubicalChainAlgebra X R)
    (b : normalizedCubicalChainAlgebra Y R) :
    cubicalChainSumTwist w (cubicalChainSumPairing R f a b) =
      cubicalChainSumPairing R f (cubicalChainSumTwist u a) (cubicalChainSumTwist v b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | of p c =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | of q d =>
      rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, cubicalChainSumPairing_lof_lof,
        cubicalChainSumTwist_lof, cubicalChainSumTwist_lof, cubicalChainSumTwist_lof,
        cubicalChainSumPairing_lof_lof]
      exact congrArg _ (twist_map_crossProduct f h c d)

end TauCeti

end
