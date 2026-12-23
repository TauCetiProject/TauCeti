/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import TauCeti.GroupTheory.Perm.Cycle.MapsTo

/-!
# Envy-free allocations up to one good (EF1)

For a finite type of indivisible goods `α`, a type of players `ι`, and valuations `u i`, an
allocation `a : α → ι` gives player `i` the `TauCeti.FairDivision.bundle` of goods mapped to `i`.
It is envy-free up to one good (`TauCeti.FairDivision.IsEF1`) if whenever player `i` prefers
player `j`'s bundle to its own, removing some single good from `j`'s bundle removes the envy.

For any nonempty `ι`, finite `α`, linear order `R`, and monotone `u : ι → Finset α → R`, an EF1
allocation exists (`TauCeti.FairDivision.exists_isEF1_of_monotone`). For finite `ι`, we induct on
`S : Finset α`, maximize the value vector among EF1 allocations on `S`, rule out every player being
envied via `Set.MapsTo.exists_isCycle`, and give the next good to an unenvied player; for infinite
`ι`, an injective allocation gives each player at most one good.

## Main definitions and results

* `TauCeti.FairDivision.bundle`: the `Finset` of goods assigned to player `i` by an allocation.
* `TauCeti.FairDivision.IsEF1`: envy-freeness up to one good for an allocation.
* `TauCeti.FairDivision.exists_isEF1_of_monotone`: existence of an EF1 allocation for monotone
  valuations into a linear order when `ι` is nonempty and `α` is finite.

## References

* R. J. Lipton, E. Markakis, E. Mossel, and A. Saberi, *On approximately fair allocations of
  indivisible goods*, EC 2004, pp. 125–131.
* S. Bouveret, Y. Chevaleyre, and N. Maudet, *Fair allocation of indivisible goods*, in
  *Handbook of Computational Social Choice*, Cambridge University Press, 2016, Theorem 12.8.
-/

public section

namespace TauCeti.FairDivision

/-- The bundle of player `i` under the allocation `a`: the goods `a` sends to `i`. -/
def bundle {ι α : Type*} [Fintype α] [DecidableEq ι] (a : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter fun g => a g = i

@[simp]
theorem mem_bundle {ι α : Type*} [Fintype α] [DecidableEq ι] {a : α → ι} {i : ι} {g : α} :
    g ∈ bundle a i ↔ a g = i := by
  simp [bundle]

/-- Envy-freeness up to one good: whenever player `i` values the bundle of `j` above its own,
removing some single good from the bundle of `j` removes the envy. -/
def IsEF1 {ι α R : Type*} [Fintype α] [DecidableEq ι] [DecidableEq α] [LE R]
    (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
    ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i)

/-- Partial EF1 condition restricted to a subset `S` of goods. -/
private def IsEF1On {ι α R : Type*} [DecidableEq ι] [DecidableEq α] [LE R]
    (u : ι → Finset α → R) (S : Finset α) (a : α → ι) : Prop :=
  ∀ i j, u i (S.filter (a · = j)) ≤ u i (S.filter (a · = i)) ∨
    ∃ g ∈ S.filter (a · = j), u i ((S.filter (a · = j)).erase g) ≤ u i (S.filter (a · = i))

/-- EF1 allocations exist for monotone valuations (Lipton–Markakis–Mossel–Saberi): with at least
one player, finitely many goods, and every valuation monotone under inclusion into a linear order,
some allocation of all the goods is envy-free up to one good. -/
theorem exists_isEF1_of_monotone {ι α R : Type*} [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [LinearOrder R]
    (u : ι → Finset α → R) (hu : ∀ i, Monotone (u i)) :
    ∃ a : α → ι, IsEF1 u a := by
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    suffices ∀ S : Finset α, ∃ a : α → ι, IsEF1On u S a from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary ι, fun _ _ => Or.inl le_rfl⟩
    | @insert g₀ S hg₀ ih =>
      obtain ⟨a, ha_ef1, ha_max⟩ :=
        Set.Finite.exists_maximalFor (fun b i => u i (S.filter (b · = i)))
          {b : α → ι | IsEF1On u S b} (Set.toFinite _) ih
      have hunenv : ∃ i, ∀ j, u j (S.filter (a · = i)) ≤ u j (S.filter (a · = j)) := by
        by_contra h
        push Not at h
        choose f hf using h
        obtain ⟨c, hc, hcs⟩ := (Set.mapsTo_univ f Set.univ).exists_isCycle
          (fun j _ heq => lt_irrefl _ (heq ▸ hf j)) Set.univ_nonempty
        have hfb : ∀ k, S.filter ((c ∘ a) · = k) = S.filter (a · = c.symm k) := fun k =>
          Finset.filter_congr fun _ _ => c.eq_symm_apply.symm
        have hge : ∀ k, u k (S.filter (a · = k)) ≤ u k (S.filter ((c ∘ a) · = k)) := fun k => by
          rw [hfb]
          by_cases hk : c.symm k ∈ c.supportFinset
          · have hck : f (c.symm k) = k := by rw [← (hcs _ hk).2, c.apply_symm_apply]
            simpa [hck] using (hf (c.symm k)).le
          · rw [Equiv.Perm.mem_supportFinset_iff, not_not, c.apply_symm_apply] at hk
            rw [← hk]
        have ha'_ef1 : IsEF1On u S (c ∘ a) := fun i j => by
          rw [hfb]
          rcases ha_ef1 i (c.symm j) with hle | ⟨g, hg, hle⟩
          · exact Or.inl (hle.trans (hge i))
          · exact Or.inr ⟨g, hg, hle.trans (hge i)⟩
        obtain ⟨j₀, hj₀⟩ := hc.nonempty_supportFinset
        have hcj : c.symm (f j₀) = j₀ := by rw [← (hcs j₀ hj₀).2, c.symm_apply_apply]
        have hle0 : u (f j₀) (S.filter ((c ∘ a) · = f j₀)) ≤ u (f j₀) (S.filter (a · = f j₀)) :=
          ha_max ha'_ef1 hge (f j₀)
        rw [hfb, hcj] at hle0
        exact not_le_of_gt (hf j₀) hle0
      obtain ⟨i₀, hi₀⟩ := hunenv
      let a' : α → ι := Function.update a g₀ i₀
      have hS : ∀ k, S.filter (a' · = k) = S.filter (a · = k) := fun k =>
        Finset.filter_congr fun g hg => by
          simp [a', Function.update_of_ne (show g ≠ g₀ from fun h => hg₀ (h ▸ hg))]
      have hins : ∀ k, (insert g₀ S).filter (a' · = k) =
          if i₀ = k then insert g₀ (S.filter (a · = k)) else S.filter (a · = k) := fun k => by
        rw [Finset.filter_insert, hS]; simp [a']
      have hmono : ∀ i, u i (S.filter (a · = i)) ≤ u i ((insert g₀ S).filter (a' · = i)) := fun i =>
        by rw [hins]; split_ifs; exact hu i (Finset.subset_insert _ _); exact le_rfl
      refine ⟨a', fun i j => ?_⟩
      by_cases hij : i = j
      · exact Or.inl (hij ▸ le_rfl)
      by_cases hj : j = i₀
      · subst hj
        have hjeq : (insert g₀ S).filter (a' · = j) = insert g₀ (S.filter (a · = j)) := by
          simp [hins]
        have hg₀' : g₀ ∉ S.filter (a · = j) := fun h => hg₀ (Finset.mem_filter.mp h).1
        refine Or.inr ⟨g₀, hjeq ▸ Finset.mem_insert_self _ _, ?_⟩
        rw [hjeq, Finset.erase_insert hg₀']
        exact (hi₀ i).trans (hmono i)
      · have hjeq : (insert g₀ S).filter (a' · = j) = S.filter (a · = j) := by
          simp [hins, Ne.symm hj]
        rw [hjeq]
        rcases ha_ef1 i j with hle | ⟨g, hg, hle⟩
        · exact Or.inl (hle.trans (hmono i))
        · exact Or.inr ⟨g, hg, hle.trans (hmono i)⟩
  · have : Infinite ι := ⟨hfin⟩
    let a : α → ι := fun g => Infinite.natEmbedding ι (Fintype.equivFin α g)
    have ha : Function.Injective a := (Infinite.natEmbedding ι).injective.comp
      (Fin.val_injective.comp (Fintype.equivFin α).injective)
    refine ⟨a, fun i j => ?_⟩
    rcases (bundle a j).eq_empty_or_nonempty with h | ⟨g, hg⟩
    · exact Or.inl (h ▸ hu i (Finset.empty_subset _))
    · refine Or.inr ⟨g, hg, ?_⟩
      have herase : (bundle a j).erase g = ∅ := by
        ext g'
        simp only [Finset.mem_erase, mem_bundle, Finset.notMem_empty, iff_false, not_and]
        exact fun hne h' => hne (ha (h'.trans (mem_bundle.mp hg).symm))
      exact herase ▸ hu i (Finset.empty_subset _)

end TauCeti.FairDivision
