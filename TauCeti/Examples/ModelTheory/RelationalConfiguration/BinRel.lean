/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.RelationalConfiguration.BinRel

/-!
# Regression examples: binary relations, linear orders and orbit closures

The action of `S∞ = Equiv.Perm ℕ` on binary relations on `ℕ` is jointly continuous, and the
linear orders form a compact invariant subset, on which every subgroup of `S∞` acts jointly
continuously. The orbit closure of a relation under a subgroup is compact, and the subgroup acts on
it jointly continuously. The orbit closure of the order of `ℕ` under the full permutation group is
the space of all linear orders. A transposition moves every linear order of `ℕ`, so the full
permutation group fixes none of them.

These are the cases of a countable set with no structure, in the empty language. They are stated
for the full permutation group `⊤`, not for an automorphism group.
-/

open TauCeti BinRel

-- The action of `S∞` on binary relations on `ℕ` is jointly continuous.
example : ContinuousSMul (Equiv.Perm ℕ) (BinRel ℕ) := inferInstance

-- The linear orders form a compact space on which every subgroup acts jointly continuously.
example : CompactSpace (linearOrders ℕ) := inferInstance

example (H : Subgroup (Equiv.Perm ℕ)) : ContinuousSMul H (linearOrders ℕ) := inferInstance

-- So is the orbit closure of a relation under a subgroup, for that subgroup.
example (H : Subgroup (Equiv.Perm ℕ)) (r : BinRel ℕ) : CompactSpace (orbitClosure H r) :=
  inferInstance

example (H : Subgroup (Equiv.Perm ℕ)) (r : BinRel ℕ) : ContinuousSMul H (orbitClosure H r) :=
  inferInstance

-- Under the full permutation group, the orbit closure of the order of `ℕ` is the space of all
-- linear orders.
example : (orbitClosure (⊤ : Subgroup (Equiv.Perm ℕ)) (ofLT ℕ) : Set (BinRel ℕ)) =
    linearOrders ℕ :=
  orbitClosure_top_eq_linearOrders ofLT_mem_linearOrders

-- A transposition moves every linear order of `ℕ`, so the full permutation group fixes none.
example (r : BinRel ℕ) (hr : r ∈ linearOrders ℕ) : Equiv.swap 0 1 • r ≠ r := by
  obtain ⟨hirr, htrans, htot⟩ := mem_linearOrders_iff_forall.1 hr
  intro h
  have h01 : r 1 0 = r 0 1 := by
    rw [← congrFun (congrFun h 0) 1, BinRel.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  rcases htot 0 1 (by decide) with h' | h'
  · exact absurd (htrans 0 1 0 h' (h01.trans h')) (by simp [hirr])
  · exact absurd (htrans 1 0 1 h' (h01.symm.trans h')) (by simp [hirr])
