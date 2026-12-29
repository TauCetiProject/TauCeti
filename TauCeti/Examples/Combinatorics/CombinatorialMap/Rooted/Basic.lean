/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Combinatorics.CombinatorialMap.Enumeration

/-!
# Examples of rooted classes of combinatorial maps

There are two planar maps on two darts, the single edge and the loop, and two rooted planar maps
with one edge, because `(2 - 1)! = 1`. The single edge has two vertices and the loop has one, so
there are three pointed rooted planar maps with one edge.

On four darts there are `54 = 9 * 3!` planar maps, hence nine rooted planar maps with two edges.
The number `54` is not divisible by `4!`, so dividing it by the number of all relabellings does not
count classes: some of these maps have a symmetry. These maps have `108 = 18 * 3!` vertices in
total, hence there are eighteen pointed rooted planar maps with two edges.

Exchanging the two darts of the loop is a symmetry of the loop, but it fixes no dart, in accordance
with the absence of symmetries of rooted connected maps. For the map made of two disjoint edges,
exchanging the two darts of the second edge is a symmetry that fixes both darts of the first edge:
connectedness is needed.
-/

open Equiv

public section

namespace TauCeti.Examples.CombinatorialMap

open TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### Two darts -/

private theorem natCard_isPlanar_two :
    Nat.card {M : CombinatorialMap (Fin 2) // M.IsPlanar} = 2 := by
  rw [natCard_isPlanar]
  decide +kernel

private theorem natCard_sigma_vertex_two :
    Nat.card (Σ M : {M : CombinatorialMap (Fin 2) // M.IsPlanar}, M.val.Vertex) = 3 := by
  rw [natCard_sigma_vertex_isPlanar]
  decide +kernel

/-- There are two rooted planar maps with one edge: the single edge and the loop. -/
theorem natCard_rootedClass_isPlanar_two :
    Nat.card (RootedClass (fun M : CombinatorialMap (Fin 2) ↦ M.IsPlanar) 0) = 2 := by
  have h := natCard_rootedClass_mul (P := fun M : CombinatorialMap (Fin 2) ↦ M.IsPlanar) (r := 0)
    (fun _ hM ↦ hM.isConnected) fun _ τ _ hM ↦ hM.smul τ
  simpa [natCard_isPlanar_two] using h

example : Nat.card (PointedRootedClass (fun M : CombinatorialMap (Fin 2) ↦ M.IsPlanar) 0) = 3 := by
  have h := natCard_pointedRootedClass_mul (P := fun M : CombinatorialMap (Fin 2) ↦ M.IsPlanar)
    (r := 0) (fun _ hM ↦ hM.isConnected) fun _ τ _ hM ↦ hM.smul τ
  simpa [natCard_sigma_vertex_two] using h

/-! ### Four darts -/

/-- There are `54` planar maps on four darts, with `108` vertices in total. Both numbers are
computed in one evaluation, because deciding connectedness is the slow step. -/
private theorem natCard_isPlanar_and_natCard_sigma_vertex_four :
    Nat.card {M : CombinatorialMap (Fin 4) // M.IsPlanar} = 54 ∧
      Nat.card (Σ M : {M : CombinatorialMap (Fin 4) // M.IsPlanar}, M.val.Vertex) = 108 := by
  rw [natCard_isPlanar, natCard_sigma_vertex_isPlanar]
  decide +kernel

example : ¬ Nat.factorial 4 ∣ 54 := by decide

example : Nat.card (RootedClass (fun M : CombinatorialMap (Fin 4) ↦ M.IsPlanar) 0) = 9 := by
  have h := natCard_rootedClass_mul (P := fun M : CombinatorialMap (Fin 4) ↦ M.IsPlanar) (r := 0)
    (fun _ hM ↦ hM.isConnected) fun _ τ _ hM ↦ hM.smul τ
  rw [natCard_isPlanar_and_natCard_sigma_vertex_four.1, Nat.card_fin] at h
  simp [Nat.factorial] at h
  omega

example : Nat.card (PointedRootedClass (fun M : CombinatorialMap (Fin 4) ↦ M.IsPlanar) 0) = 18 := by
  have h := natCard_pointedRootedClass_mul (P := fun M : CombinatorialMap (Fin 4) ↦ M.IsPlanar)
    (r := 0) (fun _ hM ↦ hM.isConnected) fun _ τ _ hM ↦ hM.smul τ
  rw [natCard_isPlanar_and_natCard_sigma_vertex_four.2, Nat.card_fin] at h
  simp [Nat.factorial] at h
  omega

/-! ### Symmetries -/

-- The swap is a symmetry of the loop, and it fixes no dart.
example : (swap 0 1 : Perm (Fin 2)) • loop = loop ∧ ∀ d : Fin 2, swap 0 1 d ≠ d := by
  refine ⟨CombinatorialMap.ext ?_ ?_, by decide⟩
  · rw [smul_σ, loop, ofFinTwo]
    decide
  · rw [smul_α, loop, ofFinTwo]
    decide

-- Exchanging the darts `2` and `3` is a symmetry of the map made of two disjoint edges that fixes
-- the dart `0`. This map is not connected.
example : (swap 2 3 : Perm (Fin 4)) • twoEdges = twoEdges ∧ swap 2 3 (0 : Fin 4) = 0 ∧
    ¬ twoEdges.IsConnected := by
  refine ⟨CombinatorialMap.ext ?_ ?_, by decide, not_isConnected_twoEdges⟩
  · rw [smul_σ, twoEdges, ofFinFour]
    decide
  · rw [smul_α, twoEdges, ofFinFour]
    decide

end TauCeti.Examples.CombinatorialMap
