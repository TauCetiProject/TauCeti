/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.GameTheory.FairDivision.Allocation
import TauCeti.GroupTheory.Perm.Cycle.MapsTo
/-!
# Existence of envy-free allocations up to one good (EF1)

The definitions `bundle` and `IsEF1` are in `TauCeti.GameTheory.FairDivision.Allocation`.
With at least one player, finitely many goods, and valuations into a total preorder that are
monotone under inclusion, some allocation of all the goods is envy-free up to one good
(`exists_isEF1_of_monotone`; Lipton–Markakis–Mossel–Saberi, EC 2004; adapting
Bouveret–Chevaleyre–Maudet, *Handbook of Computational Social Choice*, 2016, Theorem 12.8,
whose conclusion is bounded envy).
-/
public section
namespace TauCeti.FairDivision
variable {ι α R : Type*}
section
variable [DecidableEq ι] [DecidableEq α]
section
variable {u : ι → Finset α → R} {a : α → ι}
private theorem IsEF1.transfer [Fintype α] [Preorder R] (ha : IsEF1 u a) {i k : ι} {B : Finset α}
    (hle : u i (bundle a i) ≤ u i B) :
    u i (bundle a k) ≤ u i B ∨ ∃ g ∈ bundle a k, u i ((bundle a k).erase g) ≤ u i B :=
  (isEF1_iff.1 ha i k).elim (fun h => Or.inl (h.trans hle)) fun ⟨g, hg, h⟩ =>
    Or.inr ⟨g, hg, h.trans hle⟩
private theorem exists_unenvied_of_maximal [Fintype α] [Finite ι] [Nonempty ι] [Preorder R]
    [@Std.Total R (· ≤ ·)]
    (hmax : MaximalFor (· ∈ {b | IsEF1 u b}) (fun b i => u i (bundle b i)) a) :
    ∃ i, ∀ j, u j (bundle a i) ≤ u j (bundle a j) := by
  have : Fintype ι := Fintype.ofFinite ι; by_contra h; push Not at h; choose f hn using h
  have hf j : u (f j) (bundle a (f j)) < u (f j) (bundle a j) :=
    lt_of_le_not_ge ((total_of (· ≤ ·) _ _).resolve_right (hn j)) (hn j)
  obtain ⟨c, hc, hcs⟩ := (Set.mapsTo_univ f Set.univ).exists_isCycle
    (fun j _ heq => lt_irrefl _ (heq ▸ hf j)) Set.univ_nonempty
  have hge : ∀ k, u k (bundle a k) ≤ u k (bundle (c ∘ a) k) := fun k => by
    rw [bundle_equiv_comp]
    by_cases hk : c.symm k ∈ c.supportFinset
    · have hck : f (c.symm k) = k := by rw [← (hcs _ hk).2, c.apply_symm_apply]
      simpa [hck] using (hf (c.symm k)).le
    · rw [Equiv.Perm.mem_supportFinset_iff, not_not, c.apply_symm_apply] at hk; rw [← hk]
  have hef1 : IsEF1 u (c ∘ a) := isEF1_iff.2 fun i j => by
    rw [bundle_equiv_comp]; exact hmax.1.transfer (hge i)
  obtain ⟨j₀, hj₀⟩ := hc.nonempty_supportFinset; have hle0 := hmax.2 hef1 hge (f j₀)
  dsimp only at hle0
  rw [bundle_equiv_comp, show c.symm (f j₀) = j₀ by
    rw [← (hcs j₀ hj₀).2, c.symm_apply_apply]] at hle0
  exact not_le_of_gt (hf j₀) hle0
private theorem isEF1_update_insert [Fintype α] [Preorder R] {S : Finset α} {g₀ : α} {i₀ : ι}
    (ha : IsEF1 (fun i B => u i (B ∩ S)) a) (hu : ∀ i, Monotone (u i)) (hg₀ : g₀ ∉ S)
    (hi₀ : ∀ j, u j (bundle a i₀ ∩ S) ≤ u j (bundle a j ∩ S)) :
    IsEF1 (fun i B => u i (B ∩ insert g₀ S)) (Function.update a g₀ i₀) := by
  set a' := Function.update a g₀ i₀ with ha'
  have hnotS (B : Finset α) : g₀ ∉ B ∩ S := fun h => hg₀ (Finset.mem_of_mem_inter_right h)
  have hins (k : ι) : bundle a' k ∩ insert g₀ S =
      if i₀ = k then insert g₀ (bundle a k ∩ S) else bundle a k ∩ S := by
    rw [ha', bundle_update]; split_ifs
    · exact (Finset.insert_inter_distrib _ _ _).symm
    · rw [Finset.erase_inter_comm, Finset.erase_insert hg₀]
  have hmono (i : ι) : u i (bundle a i ∩ S) ≤ u i (bundle a' i ∩ insert g₀ S) := by
    rw [hins]; split_ifs <;> [exact hu i (Finset.subset_insert _ _); exact le_rfl]
  have herase (B : Finset α) : B.erase g₀ ∩ S = B ∩ S := (Finset.erase_inter _ _ _).trans
    (Finset.erase_eq_of_notMem (hnotS B))
  refine isEF1_iff.2 fun i j => ?_
  by_cases hj : j = i₀
  · subst hj
    refine Or.inr ⟨g₀, by simp [a', bundle_update], ?_⟩
    rw [Finset.erase_inter, hins, ite_eq_left rfl, Finset.erase_insert (hnotS _)]
    exact (hi₀ i).trans (hmono i)
  have hbj : bundle a' j = (bundle a j).erase g₀ := by
    rw [ha', bundle_update, ite_eq_right (Ne.symm hj)]
  have hjeq : bundle a' j ∩ insert g₀ S = bundle a j ∩ S := by
    rw [hins, ite_eq_right (Ne.symm hj)]
  rcases ha.transfer (k := j) (le_refl (u i (bundle a i ∩ S))) with h | ⟨g, hg, h⟩
  · rw [hjeq]; exact Or.inl (h.trans (hmono i))
  by_cases hgg : g = g₀
  · subst hgg; rw [herase] at h; rw [hjeq]; exact Or.inl (h.trans (hmono i))
  refine Or.inr ⟨g, by rw [hbj, Finset.mem_erase]; exact ⟨hgg, hg⟩, ?_⟩
  rw [Finset.erase_inter, hjeq, ← Finset.erase_inter]; exact h.trans (hmono i)
end
/-- EF1 allocations exist for monotone valuations (Lipton–Markakis–Mossel–Saberi): with at least
one player, finitely many goods, and every valuation monotone under inclusion into a total preorder,
some allocation of all the goods is envy-free up to one good. -/
theorem exists_isEF1_of_monotone [Nonempty ι] [Fintype α] [Preorder R] [@Std.Total R (· ≤ ·)]
    (u : ι → Finset α → R) (hu : ∀ i, Monotone (u i)) : ∃ a : α → ι, IsEF1 u a := by
  by_cases hfin : Finite ι
  · suffices ∀ S : Finset α, ∃ a : α → ι, IsEF1 (fun i B => u i (B ∩ S)) a by
      obtain ⟨a, ha⟩ := this Finset.univ; simp only [Finset.inter_univ] at ha; exact ⟨a, ha⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary ι, isEF1_iff.2 fun _ _ => Or.inl (by simp)⟩
    | @insert g₀ S hg₀ ih =>
      obtain ⟨a, hmax⟩ := Set.Finite.exists_maximalFor (fun b i => u i (bundle b i ∩ S))
        {b : α → ι | IsEF1 (fun i B => u i (B ∩ S)) b} (Set.toFinite _) ih
      obtain ⟨i₀, hi₀⟩ := exists_unenvied_of_maximal hmax
      exact ⟨_, isEF1_update_insert hmax.1 hu hg₀ hi₀⟩
  · have : Infinite ι := ⟨hfin⟩
    exact ⟨_, isEF1_of_injective (fun i _ => hu i (Finset.empty_subset _))
      ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp
        (Fintype.equivFin α).injective))⟩
end
end TauCeti.FairDivision
