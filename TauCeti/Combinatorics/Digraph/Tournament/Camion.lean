/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Connectivity
import TauCeti.GroupTheory.Perm.Splice
import Mathlib.Data.Finset.Max

/-!
# Camion's theorem

A finite tournament on at least two vertices has a spanning cycle if and only if it is strongly
connected. The forward implication holds for every finite digraph. For the converse, a longest
directed cycle can absorb a vertex with arcs in both directions to the cycle. Every remaining
vertex therefore either dominates the whole cycle or is dominated by it. An arc from the latter
class to the former would allow two vertices to be inserted; strong connectivity rules out the
resulting partition.

For Camion's theorem (1959), see J. W. Moon, *Topics on Tournaments* (1968), §4, p. 7.
Here we use a longest-cycle argument, with `Equiv.Perm.IsCycleOn.mul_swap_insert` for insertions.
-/

public section

open Equiv Equiv.Perm Relation

namespace Digraph

variable {V : Type*} {T : Digraph V}

namespace IsTournament

section LongestCycle

variable {s : Finset V} {σ : Perm V}
    (hc : σ.IsCycleOn (s : Set V)) (hf : ∀ x ∉ s, σ x = x)
    (he : ∀ a ∈ s, T.Adj a (σ a))
    (hm : ∀ (t : Finset V) (τ : Perm V), τ.IsCycleOn (t : Set V) →
      (∀ x ∉ t, τ x = x) → (∀ a ∈ t, T.Adj a (τ a)) → t.card ≤ s.card)

include hc hf he hm

private theorem not_insert {a x : V} (ha : a ∈ s) (hx : x ∉ s)
    (hax : T.Adj a x) (hxa : T.Adj x (σ a)) : False := by
  classical
  -- Replace the arc from `a` to `σ a` by the two arcs through `x`.
  have hcycle := hc.mul_swap_insert ha (hf x hx) hx
  have hfix : ∀ z ∉ insert x s, (σ * swap a x) z = z := by
    intro z hz
    simp only [Finset.mem_insert, not_or] at hz
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hz.2).symm hz.1, hf z hz.2]
  have hadj : ∀ z ∈ insert x s, T.Adj z ((σ * swap a x) z) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simpa using hxa
    · by_cases hza : z = a
      · subst z
        simpa [hf x hx] using hax
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hza (ne_of_mem_of_not_mem hz hx)]
        exact he z hz
  have := hm (insert x s) (σ * swap a x) (by simpa using hcycle) hfix hadj
  simp [Finset.card_insert_of_notMem hx] at this

private theorem not_insert_two {a x y : V} (ha : a ∈ s) (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (hax : T.Adj a x) (hxy' : T.Adj x y) (hya : T.Adj y (σ a)) : False := by
  classical
  have hax' : a ≠ x := ne_of_mem_of_not_mem ha hx
  have hay' : a ≠ y := ne_of_mem_of_not_mem ha hy
  have hy' : y ∉ insert x s := by simp [hxy.symm, hy]
  -- Insert the directed path from `a` through `x` and `y` to `σ a`.
  have hcycle := (hc.mul_swap_insert ha (hf x hx) hx).mul_swap_insert (p := y) (a := x)
    (Set.mem_insert x _) (by simp [swap_apply_def, hf y hy, hxy.symm, hay'.symm])
    (by simpa using hy')
  have hfix : ∀ z ∉ insert y (insert x s), ((σ * swap a x) * swap x y) z = z := by
    intro z hz
    simp only [Finset.mem_insert, not_or] at hz
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hz.2.1 hz.1, Perm.mul_apply,
      swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hz.2.2).symm hz.2.1, hf z hz.2.2]
  have hadj : ∀ z ∈ insert y (insert x s),
      T.Adj z (((σ * swap a x) * swap x y) z) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simpa [swap_apply_def, Perm.mul_apply, hax'] using hya
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa [swap_apply_def, Perm.mul_apply, hf y hy, hxy.symm, hay'.symm] using hxy'
      · by_cases hza : z = a
        · subst z
          simpa [swap_apply_def, Perm.mul_apply, hax', hay', hf x hx] using hax
        · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hz hx)
            (ne_of_mem_of_not_mem hz hy), Perm.mul_apply,
            swap_apply_of_ne_of_ne hza (ne_of_mem_of_not_mem hz hx)]
          exact he z hz
  have := hm (insert y (insert x s)) ((σ * swap a x) * swap x y)
    (by simpa using hcycle) hfix hadj
  simp [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy'] at this

private theorem uniform_of_notMem (hT : T.IsTournament) {x : V} (hx : x ∉ s) :
    (∀ a ∈ s, T.Adj a x) ∨ ∀ a ∈ s, T.Adj x a := by
  classical
  by_cases hin : ∃ a ∈ s, T.Adj a x
  · left
    obtain ⟨a, ha, hax⟩ := hin
    intro b hb
    obtain ⟨n, rfl⟩ := hc.exists_pow_eq' s.finite_toSet ha hb
    induction n with
    | zero => exact hax
    | succ n ih =>
      have hmem : (σ ^ n) a ∈ s := by simpa [Perm.coe_pow] using hc.1.1.iterate n ha
      have hnext : σ ((σ ^ n) a) ∈ s := hc.1.mapsTo hmem
      have hnot := not_insert hc hf he hm hmem hx (ih hmem)
      simpa [pow_succ', Perm.mul_apply] using
        (hT.adj_iff_not_adj (ne_of_mem_of_not_mem hnext hx)).2 hnot
  · right
    intro a ha
    exact (hT.adj_iff_not_adj (ne_of_mem_of_not_mem ha hx).symm).2
      (fun h => hin ⟨a, ha, h⟩)

private theorem eq_univ_of_max [Fintype V] (hT : T.IsTournament)
    (hstrong : ∀ u v, ReflTransGen T.Adj u v) (hs : s.Nonempty) : s = Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := hs
  -- The vertices dominated by the cycle cannot have an arc leaving their class.
  let D : Set V := {x | x ∉ s ∧ ∀ b ∈ s, T.Adj b x}
  have hclosed : ∀ x ∈ D, ∀ y, T.Adj x y → y ∈ D := by
    intro x hx y hxy
    by_cases hy : y ∈ s
    · exact (hT.asymm x y hxy (hx.2 y hy)).elim
    obtain hin | hout := uniform_of_notMem hc hf he hm hT hy
    · exact ⟨hy, hin⟩
    · exact (not_insert_two hc hf he hm ha hx.1 hy (hT.ne_of_adj hxy)
        (hx.2 a ha) hxy (hout (σ a) (hc.1.1 ha))).elim
  have hD : ∀ x, x ∉ D := by
    intro x hx
    have hreach : ∀ y, ReflTransGen T.Adj x y → y ∈ D := by
      intro y hxy
      induction hxy with
      | refl => exact hx
      | @tail y z _ hyz ih => exact hclosed y ih z hyz
    exact (hreach a (hstrong x a)).1 ha
  apply Finset.eq_univ_of_forall
  intro x
  by_contra hx
  apply hT.forall_reflTransGen_adj_iff_not_exists_dominating_partition.1 hstrong
  refine ⟨(s : Set V), ⟨a, ha⟩, ⟨x, hx⟩, ?_⟩
  intro u hu v hv
  exact ((uniform_of_notMem hc hf he hm hT hv).resolve_left
    (fun h => hD v ⟨hv, h⟩)) u hu

end LongestCycle

private theorem exists_cycleOn [Nontrivial V] (hT : T.IsTournament)
    (hstrong : ∀ u v, ReflTransGen T.Adj u v) :
    ∃ (s : Finset V) (σ : Perm V), s.Nonempty ∧ σ.IsCycleOn (s : Set V) ∧
      (∀ x ∉ s, σ x = x) ∧ ∀ a ∈ s, T.Adj a (σ a) := by
  classical
  let x := Classical.arbitrary V
  obtain ⟨u, v, hxu, huv, hvx⟩ := hT.exists_adj_adj_adj hstrong x
  have hxu' := hT.ne_of_adj hxu
  have huv' := hT.ne_of_adj huv
  have hvu' := huv'.symm
  have hvx' := hT.ne_of_adj hvx
  let l := [x, u, v]
  have hn : l.Nodup := by simp [l, hxu', huv', hvx'.symm]
  refine ⟨l.toFinset, l.formPerm, ⟨x, by simp [l]⟩, ?_, ?_, ?_⟩
  · simpa using hn.isCycleOn_formPerm
  · intro z hz
    exact l.formPerm_apply_of_notMem (by simpa using hz)
  · intro z hz
    simp only [List.mem_toFinset, l, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp_all [l, List.formPerm_cons_cons, swap_apply_def]

/-- **Camion's theorem.** A finite tournament on at least two vertices has a spanning cycle
if and only if every vertex is reachable from every other along arcs.
The assumption of at least two vertices is expressed by `Nontrivial V`. -/
theorem exists_isSpanningCycle_iff [Finite V] [Nontrivial V] (hT : T.IsTournament) :
    (∃ σ, T.IsSpanningCycle σ) ↔ ∀ u v, ReflTransGen T.Adj u v := by
  classical
  let := Fintype.ofFinite V
  refine ⟨fun ⟨σ, hσ⟩ => hσ.forall_reflTransGen_adj, fun hstrong => ?_⟩
  let P (s : Finset V) := ∃ σ : Perm V, σ.IsCycleOn (s : Set V) ∧
    (∀ x ∉ s, σ x = x) ∧ ∀ a ∈ s, T.Adj a (σ a)
  obtain ⟨s₀, σ₀, hs₀, hc₀, hf₀, he₀⟩ := hT.exists_cycleOn hstrong
  have hnonempty : ((Finset.univ : Finset (Finset V)).filter P).Nonempty :=
    ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ₀, hc₀, hf₀, he₀⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ Finset.card hnonempty
  obtain ⟨σ, hc, hf, he⟩ := (Finset.mem_filter.1 hs).2
  have hm (t : Finset V) (τ : Perm V) (ht : τ.IsCycleOn (t : Set V))
      (hfix : ∀ x ∉ t, τ x = x) (hadj : ∀ a ∈ t, T.Adj a (τ a)) : t.card ≤ s.card :=
    hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ _, τ, ht, hfix, hadj⟩)
  have hsne : s.Nonempty := Finset.card_pos.1
    (lt_of_lt_of_le (Finset.card_pos.2 hs₀) (hm s₀ σ₀ hc₀ hf₀ he₀))
  have hsfull := eq_univ_of_max hc hf he hm hT hstrong hsne
  refine ⟨σ, ?_, inferInstance, ?_⟩
  · simpa [hsfull] using hc
  · intro v
    exact he v (hsfull ▸ Finset.mem_univ v)

end IsTournament

end Digraph
