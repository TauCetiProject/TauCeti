/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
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
(`Set.forall_exists_injective_iff_infinite`). A countable family of infinite sets has a system
of distinct representatives (`Set.exists_injective_forall_mem_of_forall_infinite`).

The pigeonhole principle for sets: a map from an infinite set into a finite set has an infinite
fiber (`Set.Infinite.exists_infinite_fiber_of_mapsTo`).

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

end Set.Infinite

namespace Set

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

/-- **Distinct representatives of infinite sets.** For a countable family of infinite sets, one can
choose pairwise distinct elements, one from each set. -/
theorem exists_injective_forall_mem_of_forall_infinite {ι α : Type*} [Countable ι] {t : ι → Set α}
    (ht : ∀ i, (t i).Infinite) : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have hlt (i : ι) : Finite {j // e j < e i} :=
    ((finite_lt_nat (e i)).preimage he.injOn).to_subtype
  -- Choose the elements one after another, avoiding the finitely many already chosen.
  have hnew (i : ι) (g : {j // e j < e i} → α) : ∃ a ∈ t i, a ∉ range g :=
    ((ht i).sdiff (finite_range g)).nonempty
  choose c hc hcg using hnew
  let f : ι → α := (measure e).wf.fix fun i g ↦ c i fun j ↦ g j j.property
  have hf (i : ι) : f i = c i fun j ↦ f j := (measure e).wf.fix_eq _ i
  have hne {i j : ι} (h : e i < e j) : f i ≠ f j := fun hij ↦
    hcg j (fun l ↦ f l) ⟨⟨i, h⟩, hij.trans (hf j)⟩
  refine ⟨f, fun i j hij ↦ he ?_, fun i ↦ hf i ▸ hc i _⟩
  by_contra h
  exact (lt_or_gt_of_ne h).elim (fun h ↦ hne h hij) fun h ↦ hne h hij.symm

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
