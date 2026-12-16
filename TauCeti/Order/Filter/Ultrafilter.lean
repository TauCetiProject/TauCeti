/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Lifting ultrafilters along maps, and countable incompleteness

Let `f : α → β` and let `𝒰` be an ultrafilter on `β`. If `f` carries every member of a filter `l`
on `α` onto a member of `𝒰`, then `𝒰` is the image under `f` of an ultrafilter on `α` finer than
`l` (`Ultrafilter.exists_le_map_eq`). This generalizes Mathlib's
`Ultrafilter.ofComapInfPrincipal`, which is the case of a principal filter `l = 𝓟 s`.

For example, if `f` is an open map and `𝒰` converges to `f x`, then `l = 𝓝 x` satisfies the
hypothesis, so `𝒰` lifts to an ultrafilter converging to `x`. This is how convergence in an orbit
space is lifted to convergence of representatives, for instance to prove that an action on an
orbit space is proper.

An ultrafilter that is not countably complete contains a decreasing sequence of sets with empty
intersection (`Ultrafilter.exists_antitone_iInter_eq_empty`), and a nontrivial filter finer than
the cofinite filter on a countable type is not countably complete
(`Filter.not_countableInterFilter_of_le_cofinite`).
-/

public section

open Filter

namespace Ultrafilter

variable {α β : Type*}

/-- **Lifting an ultrafilter along a map.** If `f` carries every member of a filter `l` onto a
member of an ultrafilter `𝒰`, then `𝒰` is the image under `f` of an ultrafilter finer than `l`. -/
theorem exists_le_map_eq {f : α → β} {l : Filter α} (𝒰 : Ultrafilter β)
    (h : ∀ s ∈ l, f '' s ∈ 𝒰) : ∃ 𝒱 : Ultrafilter α, ↑𝒱 ≤ l ∧ 𝒱.map f = 𝒰 := by
  have : (Filter.comap f 𝒰 ⊓ l).NeBot := by
    refine ⟨fun h₀ ↦ ?_⟩
    obtain ⟨t, ht, s, hs, hts⟩ := Filter.inf_eq_bot_iff.1 h₀
    obtain ⟨u, hu, hut⟩ := Filter.mem_comap.1 ht
    obtain ⟨_, ⟨a, ha, rfl⟩, hau⟩ := 𝒰.nonempty_of_mem (𝒰.inter_mem (h s hs) hu)
    exact (Set.eq_empty_iff_forall_notMem.1 hts) a ⟨hut hau, ha⟩
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_le (Filter.comap f 𝒰 ⊓ l)
  refine ⟨𝒱, h𝒱.trans inf_le_right, coe_le_coe.1 ?_⟩
  rw [coe_map]
  exact map_le_iff_le_comap.2 (h𝒱.trans inf_le_left)

/-- An ultrafilter that is not countably complete contains a decreasing sequence of sets whose
intersection is empty. -/
theorem exists_antitone_iInter_eq_empty {ι : Type*} (U : Ultrafilter ι)
    (hU : ¬CountableInterFilter (U : Filter ι)) :
    ∃ J : ℕ → Set ι, Antitone J ∧ (∀ n, J n ∈ U) ∧ ⋂ n, J n = ∅ := by
  obtain ⟨S, hSc, hSU, hS⟩ : ∃ S : Set (Set ι), S.Countable ∧ (∀ s ∈ S, s ∈ U) ∧ ⋂₀ S ∉ U := by
    by_contra! h
    exact hU ⟨fun S hSc hSU => h S hSc hSU⟩
  obtain ⟨t, rfl⟩ := hSc.exists_eq_range <| Set.ne_empty_iff_nonempty.1 fun h =>
    hS (by rw [h, Set.sInter_empty]; exact univ_mem)
  refine ⟨fun n => (⋂₀ Set.range t)ᶜ ∩ ⋂ k ∈ Set.Iio n, t k, fun m n hmn => ?_, fun n => ?_, ?_⟩
  · exact Set.inter_subset_inter_right _
      (Set.biInter_subset_biInter_left (Set.Iio_subset_Iio hmn))
  · exact inter_mem (compl_mem_iff_notMem.2 hS)
      ((biInter_mem (Set.finite_lt_nat n)).2 fun k _ => hSU _ (Set.mem_range_self k))
  · refine Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_
    rw [Set.mem_iInter] at hi
    refine (hi 0).1 (Set.mem_sInter.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iInter₂.1 (hi (k + 1)).2 k (Nat.lt_succ_self k)

end Ultrafilter

/-- A nontrivial filter finer than the cofinite filter on a countable type is not countably
complete: the complements of the singletons all belong to it, and their intersection is
empty. -/
theorem Filter.not_countableInterFilter_of_le_cofinite {ι : Type*} [Countable ι] (F : Filter ι)
    [F.NeBot] (hF : F ≤ cofinite) : ¬CountableInterFilter F := by
  intro _
  have h : (⋂ i : ι, ({i}ᶜ : Set ι)) ∈ F :=
    countable_iInter_mem.2 fun i => hF (Set.finite_singleton i).compl_mem_cofinite
  have h' : (⋂ i : ι, ({i}ᶜ : Set ι)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun i hi => Set.mem_iInter.1 hi i rfl
  exact F.empty_notMem (h' ▸ h)
