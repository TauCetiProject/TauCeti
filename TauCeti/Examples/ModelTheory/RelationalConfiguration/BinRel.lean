/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype
import TauCeti.ModelTheory.RelationalConfiguration.BinRel

/-!
# Regression examples: binary relations, linear orders and orbit closures

The action of `S∞ = Equiv.Perm ℕ` on binary relations on `ℕ` is jointly continuous, and the
linear orders form a compact invariant subset, on which every subgroup of `S∞` acts jointly
continuously. The orbit closure of a relation under a subgroup is compact, and the subgroup acts on
it jointly continuously. The orbit closure of the order of `ℕ` under the full
permutation group is the space of all linear orders: a finite set with a given linear order embeds
in `ℕ` as an order, and a permutation of `ℕ` extends the embedding. A transposition moves
every linear order of `ℕ`, so the full permutation group fixes none of them.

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
    linearOrders ℕ := by
  refine orbitClosure_eq_linearOrders ofLT_mem_linearOrders fun F s hs => ?_
  have hemb (α : Type) [LinearOrder α] [Finite α] : ∃ e : α → ℕ, StrictMono e :=
    (nonempty_orderEmbedding_of_finite_infinite α ℕ).elim fun e => ⟨e, e.strictMono⟩
  have := mem_linearOrders.1 hs
  -- `F`, ordered by `s`, embeds into `ℕ`, and a permutation undoes the embedding
  have : IsStrictTotalOrder F fun x y => s x y = true :=
    Subtype.val_injective.isStrictTotalOrder_onFun fun x y => s x y = true
  let _ : LinearOrder F := linearOrderOfSTO fun x y : F => s x y = true
  obtain ⟨e, he⟩ := hemb F
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair e Subtype.val he.injective
    Subtype.val_injective
  refine ⟨⟨g, Subgroup.mem_top g⟩, fun x hx y hy => ?_⟩
  have hginv (z : F) : g⁻¹ z = e z := Equiv.Perm.inv_eq_iff_eq.2 (hg z).symm
  have hlt : e ⟨x, hx⟩ < e ⟨y, hy⟩ ↔ s x y = true := he.lt_iff_lt
  rw [Subgroup.coe_mk, BinRel.smul_apply, ofLT_apply, hginv ⟨x, hx⟩, hginv ⟨y, hy⟩]
  simp [hlt]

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
