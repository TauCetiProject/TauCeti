/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparatorNetwork.Basic
public import TauCeti.Combinatorics.ComparisonTree.Counting

/-!
# Comparison trees for comparator networks

A network can be simulated by a comparison tree that records the item on each wire. At each
comparator the tree compares those items, keeping or exchanging their positions according to
the answer. Every branch has exactly as many comparisons as the network has comparators.
The simulation works for arbitrary linearly ordered values, including ties and comparators
joining a wire to itself.

Consequently a network preserves its input up to a permutation. If it sorts, its comparison
tree distinguishes every ranking, and the counting bound for comparison trees gives the
lower bound `⌈log₂ n!⌉` on its number of comparators.

## References

* Jeff Erickson, *Algorithms*, Lecture 12, Lower Bounds, §12.5 (Fall 2013):
  the counting bound for comparison sorting.
* Hans Werner Lang, *Sorting networks* and *The 0-1-principle*,
  `hwlang.de/algorithmen/sortieren/networks`: comparator networks and the zero-one principle.
-/

public section

namespace TauCeti
namespace ComparatorNetwork

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Simulate a network by a comparison tree, starting with item `π i` on wire `i`.
The leaf reached records the final item on each wire. -/
def toCompTree : ComparatorNetwork n → Equiv.Perm (Fin n) → CompTree n (Equiv.Perm (Fin n))
  | [], π => .leaf π
  | p :: c, π => .node (π p.1) (π p.2)
      (toCompTree c π) (toCompTree c ((Equiv.swap p.1 p.2).trans π))

/-- An empty network leaves the initial placement of items unchanged. -/
@[simp]
theorem toCompTree_nil (π : Equiv.Perm (Fin n)) :
    toCompTree ([] : ComparatorNetwork n) π = .leaf π := by
  rw [toCompTree]

/-- The simulation compares the items currently on the two wires of the first comparator. -/
@[simp]
theorem toCompTree_cons (p : Fin n × Fin n) (c : ComparatorNetwork n)
    (π : Equiv.Perm (Fin n)) :
    toCompTree (p :: c) π = .node (π p.1) (π p.2)
      (toCompTree c π) (toCompTree c ((Equiv.swap p.1 p.2).trans π)) := by
  rw [toCompTree]

/-- The depth of the simulation tree is the number of comparators. -/
@[simp]
theorem depth_toCompTree (c : ComparatorNetwork n) (π : Equiv.Perm (Fin n)) :
    (c.toCompTree π).depth = c.length := by
  induction c generalizing π with
  | nil => simp
  | cons p c ih => simp [ih]

/-- Every input follows a branch with exactly one comparison per comparator. -/
@[simp]
theorem cost_toCompTree (c : ComparatorNetwork n) (π : Equiv.Perm (Fin n))
    (x : Fin n → β) : (c.toCompTree π).cost x = c.length := by
  induction c generalizing π with
  | nil => simp
  | cons p c ih => simp [ih]

/-- The network output agrees with the placement recorded by its simulation tree. -/
theorem apply_eq_comp_eval_toCompTree (c : ComparatorNetwork n) (π : Equiv.Perm (Fin n))
    (x : Fin n → β) : c.apply (x ∘ π) = x ∘ (c.toCompTree π).eval x := by
  induction c generalizing π with
  | nil => simp
  | cons p c ih =>
    simp only [apply_cons, comparator_eq_ite, Function.comp_apply, toCompTree_cons,
      CompTree.eval_node]
    split_ifs with h
    · exact ih π
    · simpa only [Equiv.coe_trans, Function.comp_assoc] using
        ih ((Equiv.swap p.1 p.2).trans π)

/-- A network rearranges its input values by a permutation of its wires. -/
theorem exists_perm_apply (c : ComparatorNetwork n) (x : Fin n → β) :
    ∃ π : Equiv.Perm (Fin n), c.apply x = x ∘ π := by
  refine ⟨(c.toCompTree (Equiv.refl _)).eval x, ?_⟩
  simpa only [Equiv.coe_refl, Function.comp_id] using
    c.apply_eq_comp_eval_toCompTree (Equiv.refl _) x

/-- A monotone network output is the unique sorted rearrangement of the input. -/
theorem apply_eq_comp_sort_of_monotone (c : ComparatorNetwork n) (x : Fin n → β)
    (h : Monotone (c.apply x)) : c.apply x = x ∘ Tuple.sort x := by
  obtain ⟨π, hπ⟩ := c.exists_perm_apply x
  rw [hπ] at h ⊢
  exact Tuple.unique_monotone h (Tuple.monotone_sort x)

/-- For a sorting network, the tree starting with the identity placement outputs the inverse
of the input ranking. Thus the output placement determines the ranking uniquely. -/
theorem Sorts.eval_toCompTree {c : ComparatorNetwork n} (hc : c.Sorts Bool)
    (σ : Equiv.Perm (Fin n)) :
    (c.toCompTree (Equiv.refl _)).eval (⇑σ) = σ.symm := by
  have h := c.apply_eq_comp_eval_toCompTree (Equiv.refl _) (⇑σ)
  simp only [Equiv.coe_refl, Function.comp_id] at h
  have hs := c.apply_eq_comp_sort_of_monotone (⇑σ)
    (sorts_iff.mp (c.sorts_of_sorts_bool hc (Fin n)) σ)
  rw [h, Tuple.sort_perm, Equiv.Perm.inv_def] at hs
  apply Equiv.ext
  intro i
  exact σ.injective (congrFun hs i)

/-- A network sorting all Boolean inputs needs at least `⌈log₂ n!⌉` comparators.
No standardness or distinct-wire assumption is required. -/
theorem clog_factorial_le_length (c : ComparatorNetwork n) (hc : c.Sorts Bool) :
    Nat.clog 2 n.factorial ≤ c.length := by
  have ht : (c.toCompTree (Equiv.refl _)).Solves
      (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun σ π => π = σ.symm) := by
    rw [CompTree.solves_iff]
    intro σ _
    exact hc.eval_toCompTree σ
  obtain ⟨σ, -, hσ⟩ := ht.exists_clog_card_le_cost
    (A := Finset.univ)
    (fun σ _ τ _ π hσ hτ => by simpa using congrArg Equiv.symm (hσ.symm.trans hτ))
    Finset.univ_nonempty
  simpa [Fintype.card_perm] using hσ

end ComparatorNetwork
end TauCeti
