/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.MeasureTheory.Measure.GiryMonad
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Lower bounds for products of kernels along walks in a graph

Restricting the integral `(η ∘ₖ κ) a s = ∫⁻ b, η b s ∂(κ a)` to one intermediate state `b` bounds
the mass of `s` after the two steps below by `κ a {b} * η b s`
(`MeasureTheory.Measure.singleton_mul_apply_le_bind_apply`). Iterating this along walks of a
simple graph `G` gives a lower bound for one column of a product of kernels. Suppose that every
kernel of a list `ks` gives mass at least `c` to each step along an edge of `G`, and mass at least
`c` to staying at a state `z`. From a state `x` at distance at most `ks.length` from `z`, the chain
first follows a shortest walk of `G` to `z`, one edge per kernel, and then stays at `z` for the
remaining steps. So the product `ks.prod` moves `x` to `z` with probability at least
`c ^ ks.length` (`ProbabilityTheory.Kernel.pow_length_le_list_prod_apply_singleton`). In the
product of a list of kernels, which is their composition, the last entry of the list acts first.

This is the route of Mitra–Romeo–Sangiovanni-Vincentelli, (5.1)–(5.8), to the bound on the
column of a block of Metropolis kernels at a centre of the proposal graph.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Section 5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- **Products of kernels along walks.** Let `G` be a simple graph and `z` a state. Suppose that
every kernel of the list `ks` gives mass at least `c` to staying at `z` and to each step along an
edge of `G`. Then from every state `x` at distance at most `ks.length` from `z` in `G`, the
product `ks.prod` gives mass at least `c ^ ks.length` to `z`: follow a shortest walk to `z`, then
stay there. -/
theorem pow_length_le_list_prod_apply_singleton (G : SimpleGraph α) {z : α} {c : ℝ≥0∞}
    {ks : List (Kernel α α)} (hz : ∀ κ ∈ ks, c ≤ κ z {z})
    (hadj : ∀ κ ∈ ks, ∀ x y, G.Adj x y → c ≤ κ x {y}) {x : α} (hx : G.edist x z ≤ ks.length) :
    c ^ ks.length ≤ ks.prod x {z} := by
  induction ks using List.reverseRecOn generalizing x with
  | nil =>
    obtain rfl : x = z := by simpa using hx
    simp [one_apply, Measure.dirac_apply_of_mem]
  | append_singleton ks κ ih =>
    simp only [List.mem_append, List.mem_singleton] at hz hadj
    have ih' : ∀ y, G.edist y z ≤ ks.length → c ^ ks.length ≤ ks.prod y {z} := fun y hy ↦
      ih (fun η hη ↦ hz η (.inl hη)) (fun η hη ↦ hadj η (.inl hη)) hy
    rw [List.prod_append, List.prod_singleton, mul_def, List.length_append, List.length_singleton,
      pow_succ']
    -- The first step, by `κ`, moves to a state `y` one step closer to `z`, or stays at `z`.
    obtain ⟨y, hcy, hy⟩ : ∃ y, c ≤ κ x {y} ∧ G.edist y z ≤ ks.length := by
      rcases eq_or_ne x z with rfl | hxz
      · exact ⟨x, hz κ (.inr rfl), by simp⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hx)
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
      cases p with
      | nil => exact absurd rfl hxz
      | cons h p =>
        refine ⟨_, hadj κ (.inr rfl) _ _ h, (SimpleGraph.edist_le p).trans ?_⟩
        rw [SimpleGraph.Walk.length_cons] at hp
        rw [← hk, ← hp, List.length_append, List.length_singleton] at hx
        exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hx)
    calc c * c ^ ks.length ≤ κ x {y} * ks.prod y {z} := by gcongr; exact ih' y hy
      _ ≤ (ks.prod ∘ₖ κ) x {z} := by
        rw [comp_apply]
        exact Measure.singleton_mul_apply_le_bind_apply (κ x) ks.prod.measurable.aemeasurable y

end ProbabilityTheory.Kernel
