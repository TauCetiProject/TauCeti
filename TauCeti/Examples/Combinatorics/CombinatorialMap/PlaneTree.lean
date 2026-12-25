/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.PlaneTree
public import TauCeti.Examples.Combinatorics.CombinatorialMap.ContourMap

/-!
# Examples of rooted tree maps

There is one rooted tree map with one edge. There are two with two edges: the path rooted at one
end and the path rooted at its middle vertex. They are the classes of `12` trees on `Fin 4`.
-/

public section

namespace TauCeti.Examples.PlaneTree

open TauCeti.PlaneTree TauCeti.CombinatorialMap TauCeti.Examples.ContourMap

/-- There is one rooted tree map with one edge. -/
example : Nat.card (RootedClass (IsTree (D := Fin (2 * 1))) 0) = 1 := by
  rw [natCard_rootedClass_isTree, catalan_one]

/-- There are two rooted tree maps with two edges. -/
example : Nat.card (RootedClass (IsTree (D := Fin (2 * 2))) 0) = 2 := by
  rw [natCard_rootedClass_isTree, catalan_two]

/-- No relabelling of the darts that fixes the root carries the path rooted at one end to the path
rooted at its middle vertex: they come from different plane trees. -/
example : RootedClass.mk (P := IsTree) 0 ⟨path, isContourMap_path.isTree two_ne_zero⟩ ≠
    .mk 0 ⟨cherry, isContourMap_cherry.isTree two_ne_zero⟩ := by
  have hpath : (rootedClassEquiv 2).symm (.mk 0 ⟨path, isContourMap_path.isTree two_ne_zero⟩) =
      ⟨_, isContourMap_path.size_eq⟩ :=
    rootedClassEquiv_symm_mk_eq_iff.2 ⟨1, rfl, by simpa using isContourMap_path⟩
  have hcherry : (rootedClassEquiv 2).symm
      (.mk 0 ⟨cherry, isContourMap_cherry.isTree two_ne_zero⟩) =
        ⟨_, isContourMap_cherry.size_eq⟩ :=
    rootedClassEquiv_symm_mk_eq_iff.2 ⟨1, rfl, by simpa using isContourMap_cherry⟩
  intro h
  simpa [hpath, hcherry] using congrArg (rootedClassEquiv 2).symm h

/-- There are `2 * 3! = 12` trees on `Fin 4`: each rooted class has `3!` elements. -/
example : Nat.card {T : CombinatorialMap (Fin (2 * 2)) // T.IsTree} = 12 := by
  rw [← natCard_rootedClass_mul (r := 0) (fun _ hT ↦ hT.isPlanar.isConnected)
    (fun T τ _ hT ↦ by simpa using hT), natCard_rootedClass_isTree, catalan_two, Nat.card_fin]
  simp [Nat.factorial]

end TauCeti.Examples.PlaneTree
