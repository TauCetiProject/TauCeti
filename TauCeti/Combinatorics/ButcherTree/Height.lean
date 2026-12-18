/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.LeafCount
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Height and finite balls of rooted trees

Height counts edges from the root to a deepest leaf. It is the least radius at which
the ball recovers the entire tree. In particular, finite rooted trees are separated by
their balls, as needed for the local topology of Pagnard,
[*Local limits of Markov Branching trees and their volume growth*](https://arxiv.org/abs/1608.06968),
§2.1.
-/

public section

namespace TauCeti

namespace OrderedTree

/-- The maximum depth of a vertex, with the root at depth zero. -/
def height : OrderedTree → ℕ
  | .node _ ch => Finset.univ.sup fun i ↦ (ch i).height + 1

/-- Each child contributes its height plus the edge to the root. -/
@[simp] theorem height_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).height = Finset.univ.sup fun i ↦ (ch i).height + 1 := (rfl)

/-- Reordering siblings at any vertex preserves height. -/
theorem Swap.height_eq {t u : OrderedTree} (h : Swap t u) : t.height = u.height := by
  induction h with
  | perm ch e =>
    apply eq_of_forall_ge_iff
    intro n
    simp only [height_node, Finset.sup_le_iff, Finset.mem_univ, forall_const]
    exact (e.forall_congr_right).symm
  | child ch i _ ih =>
    simp only [height_node, Function.apply_update (fun _ ↦ height), ← ih,
      Function.update_eq_self]

/-- The height is strictly smaller than the number of vertices. -/
theorem height_lt_order (t : OrderedTree) : t.height < t.order := by
  induction t with
  | node m ch ih =>
    rw [height_node, order_node, Nat.add_comm, Nat.lt_succ_iff, Finset.sup_le_iff]
    exact fun i hi ↦ Nat.le_trans (ih i) (Finset.single_le_sum
      (f := fun j ↦ (ch j).order) (fun _ _ ↦ Nat.zero_le _) hi)

end OrderedTree

namespace ButcherTree

/-- Maximum depth in an unordered rooted tree, measured in edges. -/
noncomputable def height (t : ButcherTree) : ℕ := t.out.height

@[simp] theorem height_out (t : ButcherTree) : t.out.height = t.height := (rfl)

/-- Height is independent of the order chosen for the children. -/
@[simp] theorem height_mk (t : OrderedTree) : (mk t).height = t.height :=
  apply_out_mk_of_swap _ (fun _ _ ↦ OrderedTree.Swap.height_eq) t

/-- The height of a graft is the maximum of the child heights incremented by one,
with the empty maximum equal to zero. -/
@[simp] theorem height_node (s : Multiset ButcherTree) :
    (node s).height = (s.map fun t ↦ t.height + 1).sup := by
  obtain ⟨m, ch, rfl⟩ := exists_eq_childMultiset s
  rw [← mk_node, height_mk, OrderedTree.height_node, Finset.sup_def]
  simp [← Fin.univ_val_map, Multiset.map_map]

/-- Height is strictly smaller than the number of vertices. -/
theorem height_lt_order (t : ButcherTree) : t.height < t.order := by
  simpa only [height_out, order_out] using t.out.height_lt_order

/-- A ball reaches at most its radius and retains every level up to that radius. -/
@[simp] theorem height_trunc (r : ℕ) (t : ButcherTree) :
    (trunc r t).height = min r t.height := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [← node_children t, trunc_succ_node, height_node, height_node]
    apply eq_of_forall_ge_iff
    intro n
    simp only [Multiset.sup_le, Multiset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ih, min_le_iff]
    by_cases h : r + 1 ≤ n
    · exact iff_of_true (fun _ _ ↦ by omega) (Or.inl h)
    · simp only [h, false_or]
      exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega

/-- A truncation fixes the tree exactly when the radius reaches its deepest leaf. -/
@[simp] theorem trunc_eq_self_iff {r : ℕ} {t : ButcherTree} :
    trunc r t = t ↔ t.height ≤ r := by
  constructor
  · intro h
    exact min_eq_right_iff.mp ((height_trunc r t).symm.trans (congrArg height h))
  induction t using induction_on generalizing r with
  | h s ih =>
    rw [height_node, Multiset.sup_le]
    intro hs
    have hc (u) (hu : u ∈ s) : u.height + 1 ≤ r :=
      hs _ (Multiset.mem_map_of_mem _ hu)
    cases r with
    | zero =>
      have : s = 0 := Multiset.eq_zero_of_forall_notMem fun u hu ↦ by
        have := hc u hu
        omega
      simp [this]
    | succ r =>
      rw [trunc_succ_node]
      have he : s.map (trunc r) = s.map id := Multiset.map_congr rfl fun u hu ↦
        ih u hu (Nat.le_of_succ_le_succ (hc u hu))
      rw [he, Multiset.map_id]

/-- The collection of all finite balls determines a rooted tree. -/
theorem eq_of_forall_trunc_eq {t u : ButcherTree} (h : ∀ r, trunc r t = trunc r u) :
    t = u := by
  simpa only [trunc_eq_self_iff.mpr (le_max_left t.height u.height),
    trunc_eq_self_iff.mpr (le_max_right t.height u.height)] using h (max t.height u.height)

end ButcherTree

end TauCeti
