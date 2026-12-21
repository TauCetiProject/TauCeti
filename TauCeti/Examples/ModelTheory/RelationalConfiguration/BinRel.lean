/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.ModelTheory.RelationalConfiguration.BinRel

/-!
# Regression examples: binary relations, linear orders and orbit closures

The action of `S∞ = Equiv.Perm ℕ` on binary relations on `ℕ` is jointly continuous, and the
linear orders form a compact invariant subset. The orbit closure of the order of `ℕ` under the full
permutation group is the space of all linear orders: a finite set, ranked by a given linear order,
is placed by a permutation onto an initial segment of `ℕ` in rank order. A transposition moves
every linear order of `ℕ`, so the full permutation group fixes none of them.

These are the cases of a countable set with no structure, in the empty language. They are stated
for the full permutation group `⊤`, not for an automorphism group.
-/

open TauCeti BinRel

-- The action of `S∞` on binary relations on `ℕ` is jointly continuous.
example : ContinuousSMul (Equiv.Perm ℕ) (BinRel ℕ) := inferInstance

-- The linear orders form a compact subset.
example : IsCompact (linearOrders ℕ) := isClosed_linearOrders.isCompact

-- Under the full permutation group, the orbit closure of the order of `ℕ` is the space of all
-- linear orders.
example : (orbitClosure (⊤ : Subgroup (Equiv.Perm ℕ)) (ofLT ℕ) : Set (BinRel ℕ)) =
    linearOrders ℕ := by
  refine orbitClosure_eq_linearOrders ofLT_mem_linearOrders fun F s hs => ?_
  obtain ⟨hirr, htrans, htot⟩ := mem_linearOrders.1 hs
  -- the rank of `x` in `F`: the number of elements of `F` below `x` for `s`
  let k (x : ℕ) : ℕ := (F.filter fun z => s z x = true).card
  have hk {x y : ℕ} (hx : x ∈ F) (hxy : s x y = true) : k x < k y := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, htrans _ _ _ hz.2 hxy⟩
    · simp [hx, hxy]
    · simp [hirr]
  -- on `F`, comparing ranks is comparing for `s`
  have hks {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) : decide (k x < k y) = s x y := by
    cases hxy : s x y
    · rcases eq_or_ne x y with rfl | hne
      · simp
      · simpa using (hk hy ((htot x y hne).resolve_left (by simp [hxy]))).le
    · simpa using hk hx hxy
  have hinj : Set.InjOn k F := fun x hx y hy hxy => by
    by_contra hne
    rcases htot x y hne with h | h
    · exact (hk hx h).ne hxy
    · exact (hk hy h).ne' hxy
  -- a permutation carries the rank of each element of `F` to the element itself
  let e₁ : Fin F.card ↪ ℕ := ⟨fun i => k (F.equivFin.symm i), fun i j h =>
    F.equivFin.symm.injective (Subtype.ext (hinj (F.equivFin.symm i).property
      (F.equivFin.symm j).property h))⟩
  let e₂ : Fin F.card ↪ ℕ := ⟨fun i => F.equivFin.symm i, fun i j h =>
    F.equivFin.symm.injective (Subtype.ext h)⟩
  have := Equiv.Perm.isMultiplyPretransitive ℕ F.card
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm ℕ) e₁ e₂
  have hginv {x : ℕ} (hx : x ∈ F) : g⁻¹ x = k x := by
    have h := DFunLike.congr_fun hg (F.equivFin ⟨x, hx⟩)
    change g (k (F.equivFin.symm (F.equivFin ⟨x, hx⟩) : ℕ)) =
      (F.equivFin.symm (F.equivFin ⟨x, hx⟩) : ℕ) at h
    rw [Equiv.symm_apply_apply] at h
    rw [Equiv.Perm.inv_eq_iff_eq, h]
  refine ⟨⟨g, Subgroup.mem_top g⟩, fun x hx y hy => ?_⟩
  rw [Subgroup.coe_mk, BinRel.smul_apply, ofLT_apply, hginv hx, hginv hy, hks hx hy]

-- A transposition moves every linear order of `ℕ`, so the full permutation group fixes none.
example (r : BinRel ℕ) (hr : r ∈ linearOrders ℕ) : Equiv.swap 0 1 • r ≠ r := by
  obtain ⟨hirr, htrans, htot⟩ := mem_linearOrders.1 hr
  intro h
  have h01 : r 1 0 = r 0 1 := by
    rw [← congrFun (congrFun h 0) 1, BinRel.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  rcases htot 0 1 (by decide) with h' | h'
  · exact absurd (htrans 0 1 0 h' (h01.trans h')) (by simp [hirr])
  · exact absurd (htrans 1 0 1 h' (h01.symm.trans h')) (by simp [hirr])
