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

For a finite type of indivisible goods `α`, players `ι`, and valuations `u i`, an allocation
`a : α → ι` gives player `i` the `TauCeti.FairDivision.bundle` of goods mapped to `i`. It is
envy-free up to one good (`TauCeti.FairDivision.IsEF1`) if for all `i j`, player `i` values its
own bundle at least as much as `j`'s bundle, or at least as much as `j`'s bundle with some single
good removed.

For any nonempty `ι`, finite `α`, linear order `R`, and monotone `u : ι → Finset α → R`, an EF1
allocation exists (`TauCeti.FairDivision.exists_isEF1_of_monotone`). For finite `ι`, we induct on
`S : Finset α`, maximize the value vector among EF1 allocations on `S`, rule out every player being
envied via `Set.MapsTo.exists_isCycle`, and give the next good to an unenvied player; for infinite
`ι`, an injective allocation gives each player at most one good.

## Main definitions and results

* `TauCeti.FairDivision.bundle`, `TauCeti.FairDivision.IsEF1`: player bundles and EF1 allocations.
* `TauCeti.FairDivision.exists_isEF1_of_monotone`: existence of an EF1 allocation for monotone
  valuations into a linear order when `ι` is nonempty and `α` is finite.

## References

* R. J. Lipton, E. Markakis, E. Mossel, and A. Saberi, EC 2004, pp. 125–131.
* S. Bouveret, Y. Chevaleyre, and N. Maudet, *Handbook of Computational Social Choice*, 2016,
  Theorem 12.8.
-/

public section

namespace TauCeti.FairDivision

variable {ι α R : Type*}

/-- The bundle of player `i` under the allocation `a`: the goods `a` sends to `i`. -/
def bundle [Fintype α] [DecidableEq ι] (a : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter fun g => a g = i

@[simp]
theorem mem_bundle [Fintype α] [DecidableEq ι] {a : α → ι} {i : ι} {g : α} :
    g ∈ bundle a i ↔ a g = i := by simp [bundle]

section
variable [DecidableEq ι] [DecidableEq α]

/-- Envy-freeness up to one good: for all `i` and `j`, either
`u i (bundle a j) ≤ u i (bundle a i)`, or removing some single good from `bundle a j` makes `i`
value it at most as much as `bundle a i`. -/
def IsEF1 [Fintype α] [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
    ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i)

theorem isEF1_iff [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι} :
    IsEF1 u a ↔ ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
      ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i) := .rfl

/-- Partial EF1 condition restricted to a subset `S` of goods. -/
private def IsEF1On [LE R] (u : ι → Finset α → R) (S : Finset α) (a : α → ι) : Prop :=
  ∀ i j, u i (S.filter (a · = j)) ≤ u i (S.filter (a · = i)) ∨
    ∃ g ∈ S.filter (a · = j), u i ((S.filter (a · = j)).erase g) ≤ u i (S.filter (a · = i))

private theorem isEF1On_univ_iff [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι} :
    IsEF1On u Finset.univ a ↔ IsEF1 u a := by simp [IsEF1, IsEF1On, bundle]

private theorem IsEF1On.transfer [Preorder R] {u : ι → Finset α → R} {S : Finset α} {a : α → ι}
    (ha : IsEF1On u S a) {i k : ι} {B : Finset α} (hle : u i (S.filter (a · = i)) ≤ u i B) :
    u i (S.filter (a · = k)) ≤ u i B ∨
      ∃ g ∈ S.filter (a · = k), u i ((S.filter (a · = k)).erase g) ≤ u i B := by
  rcases ha i k with h | ⟨g, hg, h⟩
  · exact Or.inl (h.trans hle)
  · exact Or.inr ⟨g, hg, h.trans hle⟩

private theorem exists_unenvied_of_maximal [Fintype ι] [Nonempty ι] [LinearOrder R]
    {u : ι → Finset α → R} {S : Finset α} {a : α → ι}
    (hmax : MaximalFor (· ∈ {b | IsEF1On u S b}) (fun b i => u i (S.filter (b · = i))) a) :
    ∃ i, ∀ j, u j (S.filter (a · = i)) ≤ u j (S.filter (a · = j)) := by
  by_contra h; push Not at h; choose f hf using h
  obtain ⟨c, hc, hcs⟩ := (Set.mapsTo_univ f Set.univ).exists_isCycle
    (fun j _ heq => lt_irrefl _ (heq ▸ hf j)) Set.univ_nonempty
  have hfb : ∀ k, S.filter ((c ∘ a) · = k) = S.filter (a · = c.symm k) := fun k =>
    Finset.filter_congr fun _ _ => c.eq_symm_apply.symm
  have hge : ∀ k, u k (S.filter (a · = k)) ≤ u k (S.filter ((c ∘ a) · = k)) := fun k => by
    rw [hfb]
    by_cases hk : c.symm k ∈ c.supportFinset
    · have hck : f (c.symm k) = k := by rw [← (hcs _ hk).2, c.apply_symm_apply]
      simpa [hck] using (hf (c.symm k)).le
    · rw [Equiv.Perm.mem_supportFinset_iff, not_not, c.apply_symm_apply] at hk; rw [← hk]
  have ha'_ef1 : IsEF1On u S (c ∘ a) := fun i j => by rw [hfb]; exact hmax.1.transfer (hge i)
  obtain ⟨j₀, hj₀⟩ := hc.nonempty_supportFinset
  have hcj : c.symm (f j₀) = j₀ := by rw [← (hcs j₀ hj₀).2, c.symm_apply_apply]
  have hle0 : u (f j₀) (S.filter ((c ∘ a) · = f j₀)) ≤ u (f j₀) (S.filter (a · = f j₀)) :=
    hmax.2 ha'_ef1 hge (f j₀)
  rw [hfb, hcj] at hle0; exact not_le_of_gt (hf j₀) hle0

private theorem IsEF1On.update_insert [Preorder R] {u : ι → Finset α → R} {S : Finset α}
    {a : α → ι} {g₀ : α} {i₀ : ι} (ha : IsEF1On u S a) (hu : ∀ i, Monotone (u i)) (hg₀ : g₀ ∉ S)
    (hi₀ : ∀ j, u j (S.filter (a · = i₀)) ≤ u j (S.filter (a · = j))) :
    IsEF1On u (insert g₀ S) (Function.update a g₀ i₀) := by
  let a' : α → ι := Function.update a g₀ i₀
  have hS : ∀ k, S.filter (a' · = k) = S.filter (a · = k) := fun k =>
    Finset.filter_congr fun g hg => by
      simp [a', Function.update_of_ne (show g ≠ g₀ from fun h => hg₀ (h ▸ hg))]
  have hins : ∀ k, (insert g₀ S).filter (a' · = k) =
      if i₀ = k then insert g₀ (S.filter (a · = k)) else S.filter (a · = k) := fun k => by
    rw [Finset.filter_insert, hS]; simp [a']
  have hmono : ∀ i, u i (S.filter (a · = i)) ≤ u i ((insert g₀ S).filter (a' · = i)) := fun i =>
    by rw [hins]; split_ifs <;> [exact hu i (Finset.subset_insert _ _); exact le_rfl]
  intro i j
  by_cases hij : i = j
  · exact Or.inl (hij ▸ le_rfl)
  by_cases hj : j = i₀
  · subst hj
    have hjeq : (insert g₀ S).filter (a' · = j) = insert g₀ (S.filter (a · = j)) := by simp [hins]
    refine Or.inr ⟨g₀, hjeq ▸ Finset.mem_insert_self _ _, ?_⟩
    rw [hjeq, Finset.erase_insert (fun h => hg₀ (Finset.mem_filter.mp h).1)]
    exact (hi₀ i).trans (hmono i)
  · have hjeq : (insert g₀ S).filter (a' · = j) = S.filter (a · = j) := by simp [hins, Ne.symm hj]
    rw [hjeq]; exact ha.transfer (hmono i)

private theorem isEF1_of_injective [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι}
    (hu : ∀ i, Monotone (u i)) (ha : Function.Injective a) : IsEF1 u a := fun i j => by
  rcases (bundle a j).eq_empty_or_nonempty with h | ⟨g, hg⟩
  · exact Or.inl (h ▸ hu i (Finset.empty_subset _))
  · refine Or.inr ⟨g, hg, ?_⟩
    have herase : (bundle a j).erase g = ∅ := by
      ext g'; simp only [Finset.mem_erase, mem_bundle, Finset.notMem_empty, iff_false, not_and]
      exact fun hne h' => hne (ha (h'.trans (mem_bundle.mp hg).symm))
    exact herase ▸ hu i (Finset.empty_subset _)

/-- EF1 allocations exist for monotone valuations (Lipton–Markakis–Mossel–Saberi): with at least
one player, finitely many goods, and every valuation monotone under inclusion into a linear order,
some allocation of all the goods is envy-free up to one good. -/
theorem exists_isEF1_of_monotone [Nonempty ι] [Fintype α] [LinearOrder R]
    (u : ι → Finset α → R) (hu : ∀ i, Monotone (u i)) : ∃ a : α → ι, IsEF1 u a := by
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    suffices ∀ S : Finset α, ∃ a : α → ι, IsEF1On u S a by
      obtain ⟨a, ha⟩ := this Finset.univ; exact ⟨a, isEF1On_univ_iff.mp ha⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary ι, fun _ _ => Or.inl le_rfl⟩
    | @insert g₀ S hg₀ ih =>
      obtain ⟨a, hmax⟩ := Set.Finite.exists_maximalFor (fun b i => u i (S.filter (b · = i)))
        {b : α → ι | IsEF1On u S b} (Set.toFinite _) ih
      obtain ⟨i₀, hi₀⟩ := exists_unenvied_of_maximal hmax
      exact ⟨Function.update a g₀ i₀, hmax.1.update_insert hu hg₀ hi₀⟩
  · have : Infinite ι := ⟨hfin⟩
    exact ⟨fun g => Infinite.natEmbedding ι (Fintype.equivFin α g),
      isEF1_of_injective hu ((Infinite.natEmbedding ι).injective.comp
        (Fin.val_injective.comp (Fintype.equivFin α).injective))⟩

end
end TauCeti.FairDivision
