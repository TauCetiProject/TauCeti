/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.GroupTheory.GroupAction.Regular.Basic

/-!
# The translations of an affine space as a regular normal subgroup

For a ring `K`, a `K`-module `V` and an affine space `P` over `V`, the group `P ≃ᵃ[K] P` of affine
automorphisms of `P` acts on `P` by evaluation (`AffineEquiv.applyMulAction`). The translations,
the range of `AffineEquiv.constVAddHom K P`, are a normal subgroup that acts regularly on `P`, that
is, transitively and freely. So the affine group is a group with a regular normal subgroup in the
sense of Cameron, §1.7, and Dixon and Mortimer, §7.2, and the translations are a complement of the
stabilizer of each point, which `TauCeti.affineEquivStabilizerMulEquiv` identifies with
`V ≃ₗ[K] V`.

## Main results

* `TauCeti.isComplement'_range_constVAddHom_stabilizer`: the translations and the stabilizer of a
  point are complements in `P ≃ᵃ[K] P`.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

namespace TauCeti

/-- In the group of affine automorphisms of an affine space `P`, the translations and the
stabilizer of a point `a` are complements. -/
theorem isComplement'_range_constVAddHom_stabilizer (K : Type*) {V P : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] (a : P) :
    (AffineEquiv.constVAddHom K P).range.IsComplement' (MulAction.stabilizer (P ≃ᵃ[K] P) a) :=
  (AffineEquiv.constVAddHom K P).range.isComplement'_stabilizer_of_regular a

end TauCeti
