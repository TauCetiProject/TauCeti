/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.CoriVauquelinSchaeffer

/-!
# Small values of Tutte's formula

There are `2`, `9`, `54` and `378` rooted planar maps with `1`, `2`, `3` and `4` edges, and `9`
rooted planar quadrangulations with two faces. There are `36 = 2 * (3 ^ 2 * 2)` pointed rooted
planar quadrangulations with two faces, twice the number of labelled trees with two edges. This is
also `4 * 9`, since such a quadrangulation has four vertices.

## References

* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249–271, p. 254.
-/

public section

namespace TauCeti.Examples.CoriVauquelinSchaeffer

open TauCeti.CombinatorialMap

/-- The numbers of rooted planar maps with `1`, `2`, `3` and `4` edges. -/
example :
    Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * 1)) ↦ M.IsPlanar) 0) = 2 ∧
      Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * 2)) ↦ M.IsPlanar) 0) = 9 ∧
      Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * 3)) ↦ M.IsPlanar) 0) = 54 ∧
      Nat.card (RootedClass (fun M : CombinatorialMap (Fin (2 * 4)) ↦ M.IsPlanar) 0) = 378 := by
  simp only [natCard_rootedClass_isPlanar_eq_div]
  decide

/-- There are `9` rooted planar quadrangulations with two faces, and `36` pointed ones. -/
example :
    Nat.card (RootedClass (fun M : CombinatorialMap (Fin (4 * 2)) ↦
        M.IsPlanar ∧ M.IsQuadrangulation) 0) = 9 ∧
      Nat.card (PointedRootedClass (fun M : CombinatorialMap (Fin (4 * 2)) ↦
        M.IsPlanar ∧ M.IsQuadrangulation) 0) = 36 := by
  have h := add_two_mul_natCard_rootedClass_isQuadrangulation 2
  rw [catalan_two] at h
  refine ⟨by omega, ?_⟩
  rw [← Nat.card_congr (cvsEquiv 2), Nat.card_prod, natCard_labelledTree, catalan_two]
  simp

end TauCeti.Examples.CoriVauquelinSchaeffer
