/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
import TauCeti.GroupTheory.Perm.Cycle.MapsTo
/-!
# Envy-free allocations up to one good (EF1)
For finite goods `α`, players `ι` and valuations `u i`, an allocation `a : α → ι` gives player `i`
the `bundle` of goods mapped to `i`. It is envy-free up to one good (`IsEF1`) if, for all `i j`,
player `i` values its own bundle at least as much as `j`'s bundle, or at least as much as `j`'s
bundle with some single good removed. For nonempty `ι`, finite `α` and monotone `u` into a linear
order, an EF1 allocation exists (`exists_isEF1_of_monotone`, Lipton–Markakis–Mossel–Saberi, EC 2004;
adapting Bouveret–Chevaleyre–Maudet, Handbook 2016, Theorem 12.8, whose conclusion is bounded envy).
-/
public section
namespace TauCeti.FairDivision
variable {ι α R : Type*}
/-- The bundle of player `i` under the allocation `a`: the goods `a` sends to `i`. -/
def bundle [Fintype α] [DecidableEq ι] (a : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter fun g => a g = i
@[simp, grind =]
theorem mem_bundle [Fintype α] [DecidableEq ι] {a : α → ι} {i : ι} {g : α} :
    g ∈ bundle a i ↔ a g = i := by simp [bundle]
/-- Relabelling players along `σ : ι ≃ κ` gives `k` the old bundle of `σ.symm k`. -/
@[simp]
theorem bundle_equiv_comp [Fintype α] [DecidableEq ι] {κ : Type*} [DecidableEq κ] (σ : ι ≃ κ)
    (a : α → ι) (k : κ) : bundle (σ ∘ a) k = bundle a (σ.symm k) :=
  by ext g; simp [Equiv.eq_symm_apply]
/-- Updating `a` at `g` to `i` adds `g` to the bundle of `i`, and removes `g` from the others. -/
theorem bundle_update [Fintype α] [DecidableEq ι] [DecidableEq α] (a : α → ι) (g : α) (i j : ι) :
    bundle (Function.update a g i) j =
      if i = j then insert g (bundle a j) else (bundle a j).erase g := by
  ext h; by_cases hh : h = g <;> by_cases hij : i = j <;> simp [hh, hij]
/-- Bundles of distinct players are disjoint. -/
theorem disjoint_bundle [Fintype α] [DecidableEq ι] (a : α → ι) {i j : ι} (h : i ≠ j) :
    Disjoint (bundle a i) (bundle a j) :=
  Set.pairwiseDisjoint_filter a Set.univ Finset.univ (Set.mem_univ i) (Set.mem_univ j) h
/-- The bundles of all players cover every good. -/
theorem biUnion_bundle [Fintype α] [DecidableEq ι] [Fintype ι] [DecidableEq α] (a : α → ι) :
    Finset.univ.biUnion (bundle a) = Finset.univ :=
  Finset.biUnion_filter_eq_of_maps_to fun _ _ => Finset.mem_univ _
section
variable [DecidableEq ι] [DecidableEq α]
/-- Envy-freeness up to one good: for all `i` and `j`, either
`u i (bundle a j) ≤ u i (bundle a i)`, or removing some single good from `bundle a j` makes `i`
value it at most as much as `bundle a i` (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang,
*The Unreasonable Fairness of Maximum Nash Welfare*, ACM TEAC 7(3), Article 12, Definition 2.2). -/
def IsEF1 [Fintype α] [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
    ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i)
/-- Characterization of `IsEF1` in terms of player bundles. -/
theorem isEF1_iff [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι} : IsEF1 u a ↔
    ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
      ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i) := .rfl
section
variable {u : ι → Finset α → R} {a : α → ι}
private theorem IsEF1.transfer [Fintype α] [Preorder R] (ha : IsEF1 u a) {i k : ι} {B : Finset α}
    (hle : u i (bundle a i) ≤ u i B) :
    u i (bundle a k) ≤ u i B ∨ ∃ g ∈ bundle a k, u i ((bundle a k).erase g) ≤ u i B :=
  (ha i k).elim (fun h => Or.inl (h.trans hle)) fun ⟨g, hg, h⟩ => Or.inr ⟨g, hg, h.trans hle⟩
private theorem exists_unenvied_of_maximal [Fintype α] [Finite ι] [Nonempty ι] [LinearOrder R]
    (hmax : MaximalFor (· ∈ {b | IsEF1 u b}) (fun b i => u i (bundle b i)) a) :
    ∃ i, ∀ j, u j (bundle a i) ≤ u j (bundle a j) := by
  have : Fintype ι := Fintype.ofFinite ι
  by_contra h; push Not at h; choose f hf using h
  obtain ⟨c, hc, hcs⟩ := (Set.mapsTo_univ f Set.univ).exists_isCycle
    (fun j _ heq => lt_irrefl _ (heq ▸ hf j)) Set.univ_nonempty
  have hge : ∀ k, u k (bundle a k) ≤ u k (bundle (c ∘ a) k) := fun k => by
    rw [bundle_equiv_comp]
    by_cases hk : c.symm k ∈ c.supportFinset
    · have hck : f (c.symm k) = k := by rw [← (hcs _ hk).2, c.apply_symm_apply]
      simpa [hck] using (hf (c.symm k)).le
    · rw [Equiv.Perm.mem_supportFinset_iff, not_not, c.apply_symm_apply] at hk; rw [← hk]
  have hef1 : IsEF1 u (c ∘ a) := fun i j => by rw [bundle_equiv_comp]; exact hmax.1.transfer (hge i)
  obtain ⟨j₀, hj₀⟩ := hc.nonempty_supportFinset
  have hle0 := hmax.2 hef1 hge (f j₀)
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
    ext x
    rw [ha', bundle_update]; by_cases hx : x = g₀ <;> by_cases hk : i₀ = k <;> simp [hx, hk, hg₀]
  have hmono (i : ι) : u i (bundle a i ∩ S) ≤ u i (bundle a' i ∩ insert g₀ S) := by
    rw [hins]; split_ifs <;> [exact hu i (Finset.subset_insert _ _); exact le_rfl]
  have herase (B : Finset α) : B.erase g₀ ∩ S = B ∩ S := (Finset.erase_inter _ _ _).trans
    (Finset.erase_eq_of_notMem (hnotS B))
  have hSi (B : Finset α) (hB : g₀ ∉ B) : B ∩ insert g₀ S = B ∩ S :=
    Finset.inter_insert_of_notMem hB
  intro i j
  by_cases hj : j = i₀
  · subst hj
    refine Or.inr ⟨g₀, by simp [a', bundle_update], ?_⟩
    have her : (bundle a' j).erase g₀ ∩ insert g₀ S = bundle a j ∩ S := by
      ext x; by_cases hx : x = g₀ <;> simp [ha', bundle_update, hx, hg₀]
    dsimp only; rw [her]; exact (hi₀ i).trans (hmono i)
  have hbj : bundle a' j = (bundle a j).erase g₀ := by
    rw [ha', bundle_update, ite_eq_right (Ne.symm hj)]
  have hjeq : bundle a' j ∩ insert g₀ S = bundle a j ∩ S := by
    rw [hbj, hSi _ (Finset.notMem_erase _ _), herase]
  rcases ha.transfer (k := j) (le_refl (u i (bundle a i ∩ S))) with h | ⟨g, hg, h⟩
  · dsimp only; rw [hjeq]; exact Or.inl (h.trans (hmono i))
  by_cases hgg : g = g₀
  · subst hgg; rw [herase] at h; dsimp only; rw [hjeq]; exact Or.inl (h.trans (hmono i))
  refine Or.inr ⟨g, by rw [hbj, Finset.mem_erase]; exact ⟨hgg, hg⟩, ?_⟩
  have her : (bundle a' j).erase g ∩ insert g₀ S = (bundle a j).erase g ∩ S := by
    rw [hbj, Finset.erase_right_comm,
      Finset.inter_insert_of_notMem (Finset.notMem_erase _ _), herase]
  dsimp only; rw [her]; exact h.trans (hmono i)
end
private theorem isEF1_of_injective [Fintype α] [Preorder R] {u : ι → Finset α → R} {a : α → ι}
    (hu : ∀ i, Monotone (u i)) (ha : Function.Injective a) : IsEF1 u a := fun i j => by
  rcases (bundle a j).eq_empty_or_nonempty with h | ⟨g, hg⟩
  · rw [h]; exact Or.inl (hu i (Finset.empty_subset _))
  · have hs : (bundle a j).erase g = ∅ := Finset.eq_empty_of_forall_notMem fun g' hg' =>
      (Finset.mem_erase.1 hg').1 (ha ((mem_bundle.1 (Finset.mem_of_mem_erase hg')).trans
        (mem_bundle.1 hg).symm))
    exact Or.inr ⟨g, hg, by rw [hs]; exact hu i (Finset.empty_subset _)⟩
/-- EF1 allocations exist for monotone valuations (Lipton–Markakis–Mossel–Saberi): with at least
one player, finitely many goods, and every valuation monotone under inclusion into a linear order,
some allocation of all the goods is envy-free up to one good. -/
theorem exists_isEF1_of_monotone [Nonempty ι] [Fintype α] [LinearOrder R]
    (u : ι → Finset α → R) (hu : ∀ i, Monotone (u i)) : ∃ a : α → ι, IsEF1 u a := by
  by_cases hfin : Finite ι
  · suffices ∀ S : Finset α, ∃ a : α → ι, IsEF1 (fun i B => u i (B ∩ S)) a by
      obtain ⟨a, ha⟩ := this Finset.univ; simp only [Finset.inter_univ] at ha; exact ⟨a, ha⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary ι, fun _ _ => Or.inl (by simp)⟩
    | @insert g₀ S hg₀ ih =>
      obtain ⟨a, hmax⟩ := Set.Finite.exists_maximalFor (fun b i => u i (bundle b i ∩ S))
        {b : α → ι | IsEF1 (fun i B => u i (B ∩ S)) b} (Set.toFinite _) ih
      obtain ⟨i₀, hi₀⟩ := exists_unenvied_of_maximal hmax
      exact ⟨_, isEF1_update_insert hmax.1 hu hg₀ hi₀⟩
  · have : Infinite ι := ⟨hfin⟩
    exact ⟨_, isEF1_of_injective hu ((Infinite.natEmbedding ι).injective.comp
      (Fin.val_injective.comp (Fintype.equivFin α).injective))⟩
end
end TauCeti.FairDivision
