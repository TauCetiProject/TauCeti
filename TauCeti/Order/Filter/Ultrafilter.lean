/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Maps of ultrafilters and failures of intersection closure

A pushforward is principal exactly when a fiber is large. A family of large sets whose
intersection is small produces a nonprincipal pushforward to the family itself.

Let `f : α → β` and let `𝒰` be an ultrafilter on `β`. If `f` carries every member of a filter `l`
on `α` onto a member of `𝒰`, then `𝒰` is the image under `f` of an ultrafilter on `α` finer than
`l` (`Ultrafilter.exists_le_map_eq`). This generalizes Mathlib's
`Ultrafilter.ofComapInfPrincipal`, which is the case of a principal filter `l = 𝓟 s`.

For example, if `f` is an open map and `𝒰` converges to `f x`, then `l = 𝓝 x` satisfies the
hypothesis, so `𝒰` lifts to an ultrafilter converging to `x`. This is how convergence in an orbit
space is lifted to convergence of representatives, for instance to prove that an action on an
orbit space is proper.

Along an ultrafilter, a function either tends to the cofinite filter or is eventually constant
(`Ultrafilter.tendsto_cofinite_or_exists_eventually_eq`). For values in `ℕ` this says that it tends
to infinity or is eventually constant.

For an ultrafilter on `I` and a relation between `A` and `I`, every choice of a related `a : A` for
almost every `i` is eventually constant exactly when the ultrafilter is closed under the diagonal
intersections of families indexed by `A`
(`Ultrafilter.forall_exists_eventually_eq_iff_forall_diag_mem`). This is the common content of the
descriptions of normal ultrafilters by regressive functions and by diagonal intersections.

An ultrafilter that is not countably complete contains a decreasing sequence of sets with empty
intersection (`Ultrafilter.exists_antitone_iInter_eq_empty`), and a nontrivial filter finer than
the cofinite filter on a countable type is not countably complete
(`Filter.not_countableInterFilter_of_le_cofinite`). Countable completeness passes to the image of an
ultrafilter under a map, and principal ultrafilters are countably complete.
-/

public section

open Filter

namespace Ultrafilter

variable {α β : Type*}

section

open Set

variable {I : Type*} {U : Ultrafilter I}

/-- A pushforward is principal at exactly the values with a large fiber. -/
@[simp] theorem map_eq_pure_iff {B : Type*} {f : I → B} {b : B} :
    U.map f = pure b ↔ {i | f i = b} ∈ U := by
  rw [← coe_injective.eq_iff, coe_pure, (U.map f).neBot.eq_pure_iff, mem_coe, mem_map]
  rfl

/-- Along an ultrafilter, a function either tends to the cofinite filter or is eventually constant.
For values in `ℕ`, where `Nat.cofinite_eq_atTop` holds, it tends to infinity or is eventually
constant. -/
theorem tendsto_cofinite_or_exists_eventually_eq {B : Type*} (U : Ultrafilter I) (f : I → B) :
    Tendsto f U cofinite ∨ ∃ b, ∀ᶠ i in U, f i = b := by
  refine (U.map f).le_cofinite_or_eq_pure.imp (fun h ↦ ?_) fun ⟨b, hb⟩ ↦ ⟨b, tendsto_pure.1 ?_⟩
  · rwa [Tendsto, ← coe_map]
  · rw [Tendsto, ← coe_map, hb, coe_pure]

/-- Let `r` be a relation between `A` and `I`. Every function `g : I → A` with `r (g i) i` for
almost every `i` is almost everywhere constant if and only if `U` is closed under the diagonal
intersections `{i | ∀ a, r a i → i ∈ f a}` of families `f : A → Set I`. -/
theorem forall_exists_eventually_eq_iff_forall_diag_mem {A : Type*} (r : A → I → Prop) :
    (∀ g : I → A, (∀ᶠ i in U, r (g i) i) → ∃ a, ∀ᶠ i in U, g i = a) ↔
      ∀ f : A → Set I, (∀ a, f a ∈ U) → {i | ∀ a, r a i → i ∈ f a} ∈ U := by
  refine ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra hdiag
    have hc : ∀ᶠ i in U, ∃ a, r a i ∧ i ∉ f a := by
      filter_upwards [compl_mem_iff_notMem.mpr hdiag] with i hi
      simpa using hi
    have : Nonempty A := hc.exists.choose_spec.nonempty
    choose! g hg using fun i (hi : ∃ a, r a i ∧ i ∉ f a) ↦ hi
    obtain ⟨a, ha⟩ := h g (hc.mono fun i hi ↦ (hg i hi).1)
    obtain ⟨i, ⟨hi, rfl⟩, hif⟩ := ((hc.and ha).and (hf a)).exists
    exact (hg i hi).2 hif
  · by_contra! hne
    obtain ⟨i, hi, hgi⟩ := U.nonempty_of_mem (U.inter_mem (h (fun a ↦ {i | g i ≠ a}) hne) hg)
    exact hi (g i) hgi rfl

/-- If every member of `S` belongs to `U` but `⋂₀ S` does not, some map `I → S` pushes
`U` forward to a nonprincipal ultrafilter. -/
theorem exists_map_ne_pure_of_sInter_notMem {S : Set (Set I)}
    (hs : ∀ s ∈ S, s ∈ U) (hn : ⋂₀ S ∉ U) :
    ∃ f : I → S, ∀ j, U.map f ≠ pure j := by
  classical
  have hc := compl_mem_iff_notMem.mpr hn
  have hex : ∀ i ∈ (⋂₀ S)ᶜ, ∃ j : S, i ∉ j.val := by
    simp [mem_sInter]
  obtain ⟨i, hi⟩ := nonempty_of_mem hc
  have : Nonempty S := (hex i hi).nonempty
  choose! f hf using hex
  refine ⟨f, fun j hj ↦ ?_⟩
  obtain ⟨x, hx, he, hm⟩ := nonempty_of_mem
    (U.inter_mem hc (U.inter_mem (map_eq_pure_iff.mp hj) (hs j j.property)))
  exact hf x hx (by rwa [he])

end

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

/-- The image of a countably complete ultrafilter under a map is countably complete. -/
instance countableInterFilter_map (U : Ultrafilter α) [CountableInterFilter (U : Filter α)]
    (f : α → β) : CountableInterFilter (U.map f : Filter β) := by
  rw [coe_map]
  infer_instance

/-- A principal ultrafilter is countably complete. -/
instance countableInterFilter_pure (a : α) :
    CountableInterFilter ((pure a : Ultrafilter α) : Filter α) := by
  rw [coe_pure, ← principal_singleton]
  infer_instance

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
