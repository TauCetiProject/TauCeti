/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Piecewise
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Injections into infinite sets

An infinite subset of a countable type admits a self-injection that fixes any prescribed finite
subset of the target. This lets us reindex a countable sequence or an array axis into an infinite
coordinate subset while leaving distinguished coordinates unchanged.

A set is infinite exactly when it contains injective tuples of every finite length
(`Set.forall_exists_injective_iff_infinite`). A finite family of infinite sets has a system of
distinct representatives (`Set.exists_injective_forall_mem_of_forall_infinite`).

The pigeonhole principle for sets: a map from an infinite set into a finite set has an infinite
fiber (`Set.Infinite.exists_infinite_fiber_of_mapsTo`), and a bounded-range map from an infinite
type to `ℕ` has an infinite fiber (`Set.exists_infinite_fiber_of_bdd`). Intersecting an infinite
subset of a locally finite linear order with bottom with a tail `Set.Ici a` remains infinite
(`Set.Infinite.inter_Ici`).

Conversely, the image `f '' S` is finite if along a subsequence of every sequence in `S` the values
of `f` are eventually constant (`Set.finite_image_of_forall_exists_strictMono_eventually_eq`). This
is how compactness and isolation together give finiteness: a sequence has a convergent subsequence,
and near an isolated limit the sequence is eventually constant.
-/

public section

namespace Set.Infinite

/-- An injection into an infinite subset of a countable type can fix any prescribed finite
subset of its target. -/
theorem exists_injective_into_eqOn_of_finite {ι : Type*} [Countable ι]
    {S F : Set ι} (hS : S.Infinite) (hF : F.Finite) (hFS : F ⊆ S) :
    ∃ a : ι → ι, Function.Injective a ∧ (∀ i ∈ F, a i = i) ∧ ∀ k, a k ∈ S := by
  classical
  -- Fix `F` pointwise and send its complement injectively into the infinite set `S \ F`.
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let e := (hS.sdiff hF).natEmbedding
  let g : ι → ι := fun i ↦ e (f i)
  have hg : ∀ i, g i ∈ S \ F := fun i ↦ (e (f i)).property
  refine ⟨F.piecewise id g, (F.injective_piecewise_iff).2 ⟨Set.injOn_id F, ?_, ?_⟩,
    fun i hi ↦ by simp [hi], fun k ↦ ?_⟩
  · exact (Subtype.val_injective.comp (e.injective.comp hf)).injOn
  · exact fun x hx y _ h ↦ (hg y).2 (h ▸ hx)
  · by_cases hk : k ∈ F
    · simpa [hk] using hFS hk
    · simpa [hk] using (hg k).1

/-- **Pigeonhole principle for sets.** If `f` maps an infinite set `X` into a finite set `T`, then
some `c ∈ T` is the value of `f` at infinitely many points of `X`. -/
theorem exists_infinite_fiber_of_mapsTo {ι β : Type*} {X : Set ι} {T : Set β} {f : ι → β}
    (hX : X.Infinite) (hf : MapsTo f X T) (hT : T.Finite) :
    ∃ c ∈ T, {x ∈ X | f x = c}.Infinite := by
  by_contra! h
  exact hX ((hT.biUnion h).subset fun x hx ↦ mem_biUnion (hf hx) ⟨hx, rfl⟩)

/-- Intersecting an infinite subset of a locally finite linear order with bottom with a tail
`Set.Ici a` remains infinite. -/
theorem inter_Ici {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α]
    {s : Set α} (hs : s.Infinite) (a : α) : (s ∩ Set.Ici a).Infinite := by
  rw [← Set.compl_Iio, ← Set.sdiff_eq]
  exact hs.sdiff (Set.finite_Iio a)

end Set.Infinite

namespace Set

/-- **Bounded-range pigeonhole principle.** If a function `f : ι → ℕ` from an infinite type has
values bounded above by some `k : ℕ`, then some fiber `{x | f x = c}` is infinite. -/
theorem exists_infinite_fiber_of_bdd {ι : Type*} [Infinite ι] {f : ι → ℕ}
    (hf : ∃ k : ℕ, ∀ x, f x < k) :
    ∃ c : ℕ, {x | f x = c}.Infinite := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨c, -, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo
    (f := f) (T := Set.Iio k) (fun x _ => hk x) (Set.finite_lt_nat k)
  exact ⟨c, by simpa using hinf⟩

/-- A set contains injective tuples of every finite length exactly when it is infinite. -/
theorem forall_exists_injective_iff_infinite {α : Type*} (s : Set α) :
    (∀ n : ℕ, ∃ y : Fin n → α, Function.Injective y ∧ ∀ i, y i ∈ s) ↔ s.Infinite := by
  refine ⟨fun h hs => ?_, fun hs n => ?_⟩
  · have := hs.to_subtype
    obtain ⟨y, hy, hys⟩ := h (Nat.card s + 1)
    have hle := Nat.card_le_card_of_injective (fun i => (⟨y i, hys i⟩ : s))
      fun i j hij => hy (congrArg Subtype.val hij)
    simp at hle
  · exact ⟨fun i => (hs.natEmbedding s i : α),
      fun i j hij => Fin.val_injective ((hs.natEmbedding s).injective
        (Subtype.val_injective hij)),
      fun i => (hs.natEmbedding s i).property⟩

/-- A finite family of infinite sets has a system of distinct representatives. -/
theorem exists_injective_forall_mem_of_forall_infinite {ι α : Type*} [Finite ι] {t : ι → Set α}
    (ht : ∀ i, (t i).Infinite) : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  have := Fintype.ofFinite ι
  -- by Hall's theorem it is enough to choose from subsets with as many elements as `ι`
  choose T hT hcard using fun i ↦ (ht i).exists_subset_card_eq (Fintype.card ι)
  obtain ⟨f, hf, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).1 fun s ↦ by
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp
    · exact (s.card_le_univ.trans_eq (hcard i).symm).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem T hi))
  exact ⟨f, hf, fun i ↦ hT i (hfT i)⟩

/-- **Finiteness from eventually constant subsequences.** If every sequence `w` in `S` has a
subsequence `w ∘ φ` along which the values of `f` are eventually constant, then `f '' S` is
finite. -/
theorem finite_image_of_forall_exists_strictMono_eventually_eq {α β : Type*} {f : α → β}
    {S : Set α} (h : ∀ w : ℕ → α, (∀ n, w n ∈ S) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b, ∀ᶠ n in Filter.atTop, f (w (φ n)) = b) :
    (f '' S).Finite := by
  by_contra hinf
  -- Otherwise some sequence in `S` has pairwise distinct values under `f`.
  set g := Infinite.natEmbedding _ hinf
  choose w hw hwg using fun n ↦ (g n).property
  obtain ⟨φ, hφ, b, hb⟩ := h w hw
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
  have hg : g (φ N) = g (φ (N + 1)) := Subtype.ext <| by
    rw [← hwg, ← hwg, hN N le_rfl, hN (N + 1) N.le_succ]
  exact N.succ_ne_self (hφ.injective (g.injective hg)).symm

end Set
