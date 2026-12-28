/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Defs
public import TauCeti.NumberTheory.NumericalSemigroup.SemiModule
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Combinatorics.Hall.Threshold
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.Interval
import TauCeti.Data.Set.Card
import TauCeti.Order.WithBot
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Extended semi-modules

Fix natural numbers `m` and `h` and an `h`-tuple `μ` of natural numbers. An *extended
semi-module* for `μ` ([Vie06, Definition 3.4]) is a normalized semi-module `A ⊆ ℤ`
(`TauCeti.IsNormalizedSemiModule`) together with a function `φ : ℤ → ℕ ∪ {-∞}` such that

* `φ a = -∞` exactly when `a ∉ A`;
* `φ (a + h) ≥ φ a + 1`;
* `φ a ≤ max {n ≥ 0 | a + m - n h ∈ A}` (the jump `TauCeti.semiModuleJump`) for `a ∈ A`, with
  equality whenever every integer `≥ a` lies in `A`;
* `A` is the disjoint union of `h` infinite sequences along which `φ` rises by one at each step,
  the successor of `a` being `a + h` when `φ (a + h) = φ a + 1` and larger otherwise, and the
  initial values of `φ` on the sequences are `μ` up to order.

Here `-∞` is `⊥ : WithBot ℕ`. The decomposition into sequences is a condition on `(A, φ)`, not
part of the data, so an extended semi-module is determined by `φ`
(`TauCeti.ExtendedSemiModule.ext`).

For the superbasic element of `GL_h` of slope `m / h` with `m` coprime to `h`, Viehmann attaches
to each lattice in the affine Deligne–Lusztig variety of Hodge type `μ` its set `A` of leading
indices and the function `φ` whose value at a leading index `a` is the largest `n` with
`ϖ^(-n) b σ(v)` in the lattice for some `v` of leading index `a`; the resulting pairs are the
extended semi-modules for `μ`, and they index a stratification of the variety. The stratum
of `(A, φ)` has dimension the number of elements of the *chart index set*
`V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}`.

An extended semi-module is *cyclic* when `φ` equals the jump on all of `A`. For a normalized
semi-module `A`, with `m` coprime to `0 < h`, the jump is the only possible such `φ`, and it is an
extended semi-module for exactly the rearrangements of the type `TauCeti.semiModuleType m h A`.

## Main definitions

* `TauCeti.IsSequenceDecomposition h μ A φ seq`: `seq` decomposes `A` into `h` sequences along
  which `φ` rises by one, with initial values a rearrangement of `μ`.
* `TauCeti.ExtendedSemiModule m h μ`: extended semi-modules for `μ`.
* `TauCeti.ExtendedSemiModule.IsCyclic`: `φ` is the jump on all of `A`.
* `TauCeti.ExtendedSemiModule.chartIndices`: the chart index set `V`.
* `TauCeti.ExtendedSemiModule.cyclic`: the cyclic extended semi-module of a normalized
  semi-module, for any rearrangement of its type.

## Main results

* `TauCeti.exists_isSequenceDecomposition`: a decomposition into sequences exists as soon as the
  level sets of `φ` have the sizes prescribed by `μ` and satisfy a counting inequality above every
  threshold.
* `TauCeti.IsSequenceDecomposition.encard_setOf_lt`: a decomposition determines the number of
  `a ∈ A` with `φ a < n`. Hence (`TauCeti.IsSequenceDecomposition.eqOn_of_le`) two functions with
  decompositions for the same `A` and `μ` agree on `A` if one is at most the other.
* `TauCeti.IsSequenceDecomposition.sum_min_le_sum_min`: if `φ ≤ φ'` have decompositions for the
  same `A` with initial values `μ` and `ν`, then `∑ i, min n (μ i) ≤ ∑ i, min n (ν i)` for all `n`.
* `TauCeti.ExtendedSemiModule.ext`: an extended semi-module is determined by `φ`.
* `TauCeti.ExtendedSemiModule.IsCyclic.ext` and `TauCeti.ExtendedSemiModule.IsCyclic.eq_cyclic`:
  a cyclic extended semi-module is determined by `A`, and is the cyclic extended semi-module of `A`.
* `TauCeti.ExtendedSemiModule.IsCyclic.exists_perm_comp_eq_semiModuleType`: for `m` coprime to
  `h`, if a cyclic extended semi-module for `μ` exists, then `μ` is a rearrangement of the type of
  its semi-module; with `TauCeti.ExtendedSemiModule.cyclic` this gives
  `TauCeti.IsNormalizedSemiModule.exists_extendedSemiModule_isCyclic_iff`.
* `TauCeti.ExtendedSemiModule.notMem_chartIndices_of_φ_le`: there is no chart index `(a, b)` if `φ`
  rises by at most one from `a - h` to `a`.
* `TauCeti.ExtendedSemiModule.finite_chartIndices`: for `m` coprime to `h`, the chart index set of
  every extended semi-module is finite.
* `TauCeti.ExtendedSemiModule.exists_Ici_subset`: the semi-module of an extended semi-module
  contains a half-line, for arbitrary `m` and `h`.
* `TauCeti.ExtendedSemiModule.sum_eq`: an extended semi-module for `μ` has `∑ i, μ i = m`, for
  arbitrary `m` and `h`.
* `TauCeti.ExtendedSemiModule.exists_finite_forall_encard_eq_imp_eq`: an extended semi-module is
  determined by the numbers of `a ≥ c` with `φ a < n`, for finitely many pairs `(c, n)`.
* `TauCeti.finite_extendedSemiModule`: for `m` coprime to `h`, there are only finitely many
  extended semi-modules for `μ`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Definition 3.4 and Theorem 4.3.
-/

public section

namespace TauCeti

variable {m h : ℕ} {μ : Fin h → ℕ} {A : Set ℤ} {φ : ℤ → WithBot ℕ} {a c : ℤ}

/-- `seq` decomposes `A` into `h` sequences for `φ` with initial values `μ` up to order
([Vie06, Definition 3.4]): `(l, j) ↦ seq l j` is a bijection from `Fin h × ℕ` onto `A`, `φ` rises
by one from each term of a sequence to the next, the successor of `a` is `a + h` when
`φ (a + h) = φ a + 1` and is larger than `a + h` otherwise, and `l ↦ φ (seq l 0)` is a
rearrangement of `μ`. -/
structure IsSequenceDecomposition (h : ℕ) (μ : Fin h → ℕ) (A : Set ℤ) (φ : ℤ → WithBot ℕ)
    (seq : Fin h → ℕ → ℤ) : Prop where
  /-- Distinct indices give distinct terms. -/
  injective : Function.Injective fun p : Fin h × ℕ => seq p.1 p.2
  /-- The terms of the sequences are exactly the elements of `A`. -/
  range_eq : Set.range (fun p : Fin h × ℕ => seq p.1 p.2) = A
  /-- `φ` rises by one from each term to the next. -/
  φ_succ : ∀ l j, φ (seq l (j + 1)) = φ (seq l j) + 1
  /-- The successor of `a` is `a + h` when `φ (a + h) = φ a + 1`. -/
  succ_eq : ∀ l j, φ (seq l j + h) = φ (seq l j) + 1 → seq l (j + 1) = seq l j + h
  /-- The successor of `a` is larger than `a + h` when `φ (a + h) ≠ φ a + 1`. -/
  add_lt_succ : ∀ l j, φ (seq l j + h) ≠ φ (seq l j) + 1 → seq l j + h < seq l (j + 1)
  /-- The initial values of `φ` on the sequences are `μ` up to order. -/
  exists_perm : ∃ e : Equiv.Perm (Fin h), ∀ l, φ (seq l 0) = μ (e l)

/-- The height at step `j` is the initial height of the sequence plus `j`. -/
theorem IsSequenceDecomposition.φ_seq {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ A φ seq) {l : Fin h} {n : ℕ}
    (hn : φ (seq l 0) = n) (j : ℕ) : φ (seq l j) = ((n + j : ℕ) : WithBot ℕ) := by
  induction j with
  | zero => simpa using hn
  | succ j ih => rw [hseq.φ_succ, ih]; norm_cast

/-- **Sublevel sets of a decomposition.** The number of `a ∈ A` with `φ a < n` is
`∑ i, max (n - μ i) 0`. -/
theorem IsSequenceDecomposition.encard_setOf_lt {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ A φ seq) (n : ℕ) :
    {a | a ∈ A ∧ φ a < n}.encard = ∑ i, ((n - μ i : ℕ) : ℕ∞) := by
  obtain ⟨e, he⟩ := hseq.exists_perm
  let t : Finset (Fin h × ℕ) := (Finset.univ.sigma fun l => Finset.range (n - μ (e l))).map
    (Equiv.sigmaEquivProd (Fin h) ℕ).toEmbedding
  have himage : {a | a ∈ A ∧ φ a < n} = (fun p : Fin h × ℕ => seq p.1 p.2) '' t := by
    rw [← hseq.range_eq]
    ext a
    constructor
    · rintro ⟨⟨⟨l, j⟩, rfl⟩, hlt⟩
      rw [hseq.φ_seq (he l)] at hlt
      norm_cast at hlt
      exact ⟨(l, j), by simp [t]; omega, rfl⟩
    · rintro ⟨⟨l, j⟩, hlj, rfl⟩
      refine ⟨⟨(l, j), rfl⟩, ?_⟩
      have : j < n - μ (e l) := by simpa [t] using hlj
      rw [hseq.φ_seq (he l)]
      norm_cast
      omega
  rw [himage, hseq.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_map,
    Finset.card_sigma, Nat.cast_sum]
  simpa using Equiv.sum_comp e fun i => ((n - μ i : ℕ) : ℕ∞)

/-- Two functions on `A` which both admit a decomposition into sequences with initial values `μ`
agree on `A` as soon as one is at most the other. -/
theorem IsSequenceDecomposition.eqOn_of_le {φ' : ℤ → WithBot ℕ} {seq seq' : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ A φ seq) (hseq' : IsSequenceDecomposition h μ A φ' seq')
    (hle : ∀ a ∈ A, φ a ≤ φ' a) : Set.EqOn φ φ' A := by
  intro a ha
  refine (hle a ha).eq_of_not_lt fun hlt => ?_
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists_natCast.mp (bot_le.trans_lt hlt).ne'
  -- The sublevel sets below `n = φ' a` have the same finite size, but `a` lies in only one.
  have hcard := (hseq.encard_setOf_lt n).trans (hseq'.encard_setOf_lt n).symm
  have heq := Set.Finite.eq_of_subset_of_encard_le
    (s := {a | a ∈ A ∧ φ' a < n}) (t := {a | a ∈ A ∧ φ a < n})
    (Set.encard_ne_top_iff.mp (by
      rw [hseq'.encard_setOf_lt, ← Nat.cast_sum]; exact ENat.natCast_ne_top _))
    (fun c hc => ⟨hc.1, (hle c hc.1).trans_lt hc.2⟩) hcard.le
  exact (heq.superset ⟨ha, hn ▸ hlt⟩ : a ∈ A ∧ φ' a < n).2.ne hn

/-- **Comparison of types.** Let `φ ≤ φ'` on `A` be two functions that admit decompositions into
sequences with initial values `μ` and `ν`. Then `∑ i, min n (μ i) ≤ ∑ i, min n (ν i)` for all `n`.
If moreover `μ` and `ν` have the same sum, this says that `ν` is majorized by `μ`
(`TauCeti.majorizes_natCast_iff_forall_sum_min_le`). -/
theorem IsSequenceDecomposition.sum_min_le_sum_min {ν : Fin h → ℕ} {φ' : ℤ → WithBot ℕ}
    {seq seq' : Fin h → ℕ → ℤ} (hseq : IsSequenceDecomposition h μ A φ seq)
    (hseq' : IsSequenceDecomposition h ν A φ' seq') (hle : ∀ a ∈ A, φ a ≤ φ' a) (n : ℕ) :
    ∑ i, min n (μ i) ≤ ∑ i, min n (ν i) := by
  have hcard : ∑ i, (n - ν i) ≤ ∑ i, (n - μ i) := by
    have := Set.encard_le_encard (s := {a | a ∈ A ∧ φ' a < n}) (t := {a | a ∈ A ∧ φ a < n})
      fun a ha => ⟨ha.1, (hle a ha.1).trans_lt ha.2⟩
    rw [hseq.encard_setOf_lt, hseq'.encard_setOf_lt] at this
    exact_mod_cast this
  have := Finset.sum_min_add_sum_tsub Finset.univ (fun _ => n) μ
  have := Finset.sum_min_add_sum_tsub Finset.univ (fun _ => n) ν
  omega

/-! ### Existence of decompositions into sequences -/

section Existence

open Finset Function

/-- Suppose that the level sets of `φ` are finite and that, for every `n` and `c`, at least as many
integers `≥ c` have height `n + 1` as there are `a ≥ c - h` of height `n`. Then there is an
injective successor function on the set where `φ` is finite, raising `φ` by one, which sends `a` to
`a + h` when `φ (a + h) = φ a + 1` and beyond `a + h` otherwise. -/
private theorem exists_successor
    (hfin : ∀ n : ℕ, {a | φ a = n}.Finite)
    (hle : ∀ (n : ℕ) (c : ℤ),
      {a | φ a = n ∧ c ≤ a + h}.encard ≤ {a | φ a = (n + 1 : ℕ) ∧ c ≤ a}.encard) :
    ∃ s : ℤ → ℤ, Set.InjOn s {a | φ a ≠ ⊥} ∧ ∀ a, φ a ≠ ⊥ →
      φ (s a) = φ a + 1 ∧ a + h ≤ s a ∧ (φ (a + h) = φ a + 1 → s a = a + h) := by
  -- Match the translate by `h` of the level set `φ = n` with the level set `φ = n + 1`.
  have hall (n : ℕ) : ∃ f : ℤ → ℤ, (∀ a, φ a = n → φ (f (a + h)) = (n + 1 : ℕ)) ∧
      (∀ a b, φ a = n → φ b = n → f (a + h) = f (b + h) → a = b) ∧
      (∀ a, φ a = n → a + h ≤ f (a + h)) ∧
      ∀ a, φ a = n → φ (a + h) = (n + 1 : ℕ) → f (a + h) = a + h := by
    obtain ⟨f, hmaps, hinj, hf, hfix⟩ := Finset.exists_injOn_forall_le_of_forall_card_le
      (s := (hfin n).toFinset.map (addRightEmbedding (h : ℤ))) (t := (hfin (n + 1)).toFinset)
      fun c => by
        have := hle n c
        rw [filter_map, card_map, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
          ← Set.encard_coe_eq_coe_finsetCard]
        simpa [Set.ofPred_and] using this
    have hmem {a : ℤ} (ha : φ a = n) :
        a + h ∈ (hfin n).toFinset.map (addRightEmbedding (h : ℤ)) := by simpa using ha
    refine ⟨f, fun a ha => by simpa using hmaps (hmem ha), fun a b ha hb hab => ?_,
      fun a ha => hf _ (hmem ha), fun a ha hah => hfix _ (hmem ha) (by simpa using hah)⟩
    simpa using hinj (hmem ha) (hmem hb) hab
  choose f hφ hinj hf hfix using hall
  have hs {a : ℤ} (ha : φ a ≠ ⊥) : ∃ n : ℕ, φ a = n ∧ (φ a).unbotD 0 = n := by
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists_natCast.mp ha
    exact ⟨n, hn, by rw [hn, Nat.cast_withBot, WithBot.unbotD_coe]⟩
  refine ⟨fun a => f ((φ a).unbotD 0) (a + h), fun a ha b hb hab => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn, hn'⟩ := hs ha
    obtain ⟨k, hk, hk'⟩ := hs hb
    simp only [hn', hk'] at hab
    have h1 := hφ n a hn
    rw [hab, hφ k b hk] at h1
    obtain rfl : k = n := Nat.succ_injective (by exact_mod_cast h1)
    exact hinj k a b hn hk hab
  · obtain ⟨n, hn, hn'⟩ := hs ha
    simp only [hn']
    rw [hn]
    exact ⟨by simpa using hφ n a hn, hf n a hn, fun h' => hfix n a hn (by simpa using h')⟩

/-- Let `s` be an injective successor function raising `φ` by one. If `μ i ≤ n` for as many `i` as
there are integers of height `n`, then `μ i = n` for as many `i` as there are integers of height `n`
which are not successors. -/
private theorem encard_setOf_eq_sdiff_image (hcard : ∀ n : ℕ, {a | φ a = n}.encard = #{i | μ i ≤ n})
    {s : ℤ → ℤ} (hinj : Set.InjOn s {a | φ a ≠ ⊥}) (hs : ∀ a, φ a ≠ ⊥ → φ (s a) = φ a + 1) (n : ℕ) :
    ({a | φ a = n} \ s '' {a | φ a ≠ ⊥}).encard = #{i | μ i = n} := by
  have hadd := Set.encard_sdiff_add_encard_inter {a | φ a = n} (s '' {a | φ a ≠ ⊥})
  cases n with
  | zero =>
    have : {a | φ a = (0 : ℕ)} ∩ s '' {a | φ a ≠ ⊥} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨ha, b, hb, rfl⟩
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists_natCast.mp hb
      rw [Set.mem_ofPred_eq, hs b hb, hk] at ha
      exact k.succ_ne_zero (by exact_mod_cast ha)
    rw [this, Set.encard_empty, add_zero, hcard] at hadd
    simpa using hadd
  | succ n =>
    -- The elements of height `n + 1` in the image are the successors of those of height `n`.
    have himage : {a | φ a = (n + 1 : ℕ)} ∩ s '' {a | φ a ≠ ⊥} = s '' {a | φ a = n} := by
      ext a
      constructor
      · rintro ⟨ha, b, hb, rfl⟩
        obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists_natCast.mp hb
        rw [Set.mem_ofPred_eq, hs b hb, hk] at ha
        obtain rfl : k = n := Nat.succ_injective (by exact_mod_cast ha)
        exact ⟨b, hk, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        have hb' : φ b ≠ ⊥ := by rw [hb]; exact WithBot.natCast_ne_bot _
        exact ⟨by rw [Set.mem_ofPred_eq, hs b hb', hb]; norm_cast, b, hb', rfl⟩
    have hsplit : #{i | μ i ≤ n + 1} = #{i | μ i = n + 1} + #{i | μ i ≤ n} := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h₁ h₂ => by omega), ← filter_or]
      congr 1
      ext i
      simp
      omega
    have hsub : {a | φ a = n} ⊆ {a | φ a ≠ ⊥} := fun a ha =>
      Eq.trans_ne ha (WithBot.natCast_ne_bot _)
    rw [himage, (hinj.mono hsub).encard_image, hcard, hcard, hsplit, Nat.cast_add] at hadd
    exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top _) hadd

/-- Under the hypotheses of `encard_setOf_eq_sdiff_image`, the integers which are not successors can
be labelled by `Fin h` so that the one labelled `i` has height `μ i`. -/
private theorem exists_start (hcard : ∀ n : ℕ, {a | φ a = n}.encard = #{i | μ i ≤ n})
    {s : ℤ → ℤ} (hinj : Set.InjOn s {a | φ a ≠ ⊥}) (hs : ∀ a, φ a ≠ ⊥ → φ (s a) = φ a + 1) :
    ∃ b : Fin h → ℤ, Injective b ∧ (∀ i, φ (b i) = μ i) ∧
      Set.range b = {a | φ a ≠ ⊥} \ s '' {a | φ a ≠ ⊥} := by
  set S := {a | φ a ≠ ⊥} \ s '' {a | φ a ≠ ⊥}
  -- For every height there are as many labels as non-successors of that height.
  have hfiber (w : WithBot ℕ) : Nonempty ({i // (μ i : WithBot ℕ) = w} ≃ {b : S // φ b = w}) := by
    rcases eq_or_ne w ⊥ with rfl | hw
    · have : IsEmpty {i // (μ i : WithBot ℕ) = ⊥} := ⟨fun i => WithBot.natCast_ne_bot _ i.property⟩
      have : IsEmpty {b : S // φ b = ⊥} := ⟨fun b => b.val.property.1 b.property⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists_natCast.mp hw
      have hset : {a | a ∈ S ∧ φ a = n} = {a | φ a = n} \ s '' {a | φ a ≠ ⊥} := by
        ext a
        exact ⟨fun ha => ⟨ha.2, ha.1.2⟩,
          fun ha => ⟨⟨Eq.trans_ne ha.1 (WithBot.natCast_ne_bot _), ha.2⟩, ha.1⟩⟩
      have hn := encard_setOf_eq_sdiff_image hcard hinj hs n
      rw [← hset] at hn
      have hcard' : ENat.card {i // μ i = n} = ENat.card {a | a ∈ S ∧ φ a = n} := by
        rw [ENat.card_coe_set_eq, hn, ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
      exact (TauCeti.nonempty_equiv_of_enatCard_eq hcard').map fun e =>
        ((Equiv.subtypeEquivRight fun _ => Nat.cast_inj).trans e).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let e := Equiv.ofFiberEquiv fun w => (hfiber w).some
  refine ⟨fun i => e i, Subtype.val_injective.comp e.injective,
    fun i => Equiv.ofFiberEquiv_map (g := fun b : S => φ b) _ i, ?_⟩
  rw [Set.range_comp' Subtype.val e, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]

section Iterate

/-! In this section `s` is injective on the set `D` where `φ` is finite and raises `φ` by one there,
and `b` labels the elements of `D` which are not successors. -/

variable {s : ℤ → ℤ} {b : Fin h → ℤ}

/-- The successor of an integer of finite height has finite height. -/
private theorem mapsTo_successor (hs : ∀ a, φ a ≠ ⊥ → φ (s a) = φ a + 1) :
    Set.MapsTo s {a | φ a ≠ ⊥} {a | φ a ≠ ⊥} := fun a ha => by
  rw [Set.mem_ofPred_eq, hs a ha]
  exact WithBot.add_ne_bot.mpr ⟨ha, WithBot.one_ne_bot⟩

/-- Iterated successors of non-successors are pairwise distinct. -/
private theorem iterate_start_injective (hinj : Set.InjOn s {a | φ a ≠ ⊥})
    (hs : ∀ a, φ a ≠ ⊥ → φ (s a) = φ a + 1) (hb : Injective b)
    (hrange : Set.range b = {a | φ a ≠ ⊥} \ s '' {a | φ a ≠ ⊥}) :
    Injective fun p : Fin h × ℕ => s^[p.2] (b p.1) := by
  have hne (l : Fin h) (j : ℕ) : φ (s^[j] (b l)) ≠ ⊥ :=
    (mapsTo_successor hs).iterate j (hrange.subset ⟨l, rfl⟩).1
  -- Two equal terms at steps `j ≤ j'` have equal predecessors at steps `0` and `j' - j`, and a
  -- term at step `0` is not a successor.
  have key (l l' : Fin h) (j k : ℕ) (hk : s^[j] (b l) = s^[j + k] (b l')) : l = l' ∧ k = 0 := by
    induction j with
    | zero =>
      cases k with
      | zero => exact ⟨hb (by simpa using hk), rfl⟩
      | succ k =>
        refine absurd ⟨_, hne l' k, ?_⟩ (hrange.subset ⟨l, rfl⟩).2
        rw [Nat.zero_add, iterate_zero_apply, iterate_succ_apply'] at hk
        exact hk.symm
    | succ j ih =>
      rw [Nat.add_right_comm, iterate_succ_apply', iterate_succ_apply'] at hk
      exact ih (hinj (hne _ _) (hne _ _) hk)
  rintro ⟨l, j⟩ ⟨l', j'⟩ hjj'
  wlog hle : j ≤ j' generalizing l j l' j'
  · exact (this l' j' l j hjj'.symm (le_of_not_ge hle)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨rfl, rfl⟩ := key l l' j k hjj'
  rfl

/-- Every integer of finite height is an iterated successor of a non-successor. -/
private theorem range_iterate_start (hs : ∀ a, φ a ≠ ⊥ → φ (s a) = φ a + 1)
    (hrange : Set.range b = {a | φ a ≠ ⊥} \ s '' {a | φ a ≠ ⊥}) :
    Set.range (fun p : Fin h × ℕ => s^[p.2] (b p.1)) = {a | φ a ≠ ⊥} := by
  refine subset_antisymm (Set.range_subset_iff.mpr fun p =>
    (mapsTo_successor hs).iterate p.2 (hrange.subset ⟨p.1, rfl⟩).1) fun a ha => ?_
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists_natCast.mp ha
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases has : a ∈ s '' {a | φ a ≠ ⊥}
    · obtain ⟨c, hc, rfl⟩ := has
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists_natCast.mp hc
      have hkn : k + 1 = n := by
        rw [hs c hc, hk] at hn
        exact_mod_cast hn
      obtain ⟨⟨l, j⟩, rfl⟩ := ih k (by omega) c hc hk
      exact ⟨(l, j + 1), iterate_succ_apply' _ _ _⟩
    · obtain ⟨l, rfl⟩ := hrange.superset ⟨ha, has⟩
      exact ⟨(l, 0), rfl⟩

end Iterate

/-- **Existence of a decomposition into sequences.** Let `φ : ℤ → ℕ ∪ {-∞}` be `-∞` exactly off
`A`. Suppose that there are as many integers of height `n` as `i` with `μ i ≤ n`, and that at least
as many integers `≥ c` have height `n + 1` as there are `a ≥ c - h` of height `n`. Then `A`
decomposes into `h` sequences for `φ` with initial values `μ`. -/
theorem exists_isSequenceDecomposition (hbot : ∀ a, φ a = ⊥ ↔ a ∉ A)
    (hcard : ∀ n : ℕ, {a | φ a = n}.encard = #{i | μ i ≤ n})
    (hle : ∀ (n : ℕ) (c : ℤ),
      {a | φ a = n ∧ c ≤ a + h}.encard ≤ {a | φ a = (n + 1 : ℕ) ∧ c ≤ a}.encard) :
    ∃ seq, IsSequenceDecomposition h μ A φ seq := by
  obtain ⟨s, hinj, hs⟩ := exists_successor
    (fun n => Set.encard_ne_top_iff.mp (by rw [hcard]; exact ENat.natCast_ne_top _)) hle
  obtain ⟨b, hb, hφb, hrange⟩ := exists_start hcard hinj fun a ha => (hs a ha).1
  have hne (l : Fin h) (j : ℕ) : φ (s^[j] (b l)) ≠ ⊥ :=
    (mapsTo_successor fun a ha => (hs a ha).1).iterate j (hrange.subset ⟨l, rfl⟩).1
  refine ⟨fun l j => s^[j] (b l), ?_⟩
  exact
    { injective := iterate_start_injective hinj (fun a ha => (hs a ha).1) hb hrange
      range_eq := by
        rw [range_iterate_start (fun a ha => (hs a ha).1) hrange]
        ext a
        simp [hbot]
      φ_succ := fun l j => by rw [iterate_succ_apply', (hs _ (hne l j)).1]
      succ_eq := fun l j => by
        rw [iterate_succ_apply']
        exact (hs _ (hne l j)).2.2
      add_lt_succ := fun l j hj => by
        rw [iterate_succ_apply']
        refine lt_of_le_of_ne (hs _ (hne l j)).2.1 fun heq => hj ?_
        rw [heq, (hs _ (hne l j)).1]
      exists_perm := ⟨1, hφb⟩ }

end Existence

/-! ### Extended semi-modules -/

/-- An *extended semi-module* for `m`, `h` and an `h`-tuple `μ` ([Vie06, Definition 3.4]): a
normalized semi-module `A ⊆ ℤ` with a function `φ : ℤ → WithBot ℕ`, where `⊥` stands for `-∞`,
that is `⊥` exactly off `A`, rises by at least one under adding `h`, is bounded on `A` by the jump
`TauCeti.semiModuleJump m h A` with equality on every half-line contained in `A`, and admits a
decomposition of `A` into `h` sequences with initial values `μ` up to order
(`TauCeti.IsSequenceDecomposition`). -/
structure ExtendedSemiModule (m h : ℕ) (μ : Fin h → ℕ) where
  /-- The underlying semi-module. -/
  A : Set ℤ
  isNormalizedSemiModule : IsNormalizedSemiModule m h A
  /-- The function `φ`, with `⊥` standing for `-∞`. -/
  φ : ℤ → WithBot ℕ
  φ_eq_bot_iff : ∀ a, φ a = ⊥ ↔ a ∉ A
  φ_add_h : ∀ a, φ a + 1 ≤ φ (a + h)
  φ_le_semiModuleJump : ∀ a ∈ A, φ a ≤ semiModuleJump m h A a
  φ_eq_semiModuleJump : ∀ a, Set.Ici a ⊆ A → φ a = semiModuleJump m h A a
  exists_isSequenceDecomposition : ∃ seq, IsSequenceDecomposition h μ A φ seq

namespace ExtendedSemiModule

variable (E : ExtendedSemiModule m h μ)

attribute [simp] φ_eq_bot_iff

/-- `φ` is finite exactly on `A`. -/
theorem φ_ne_bot_iff : E.φ a ≠ ⊥ ↔ a ∈ E.A := by
  simp

/-- On `A`, `φ` takes a value in `ℕ`. -/
theorem exists_φ_eq_coe (ha : a ∈ E.A) : ∃ n : ℕ, E.φ a = n :=
  WithBot.ne_bot_iff_exists_natCast.mp ((E.φ_ne_bot_iff).mpr ha)

/-- The semi-module `A` is the set where `φ` is finite. -/
theorem A_eq : E.A = {a | E.φ a ≠ ⊥} := by
  ext a
  simp

/-- An extended semi-module is determined by `φ`. -/
@[ext]
theorem ext {E E' : ExtendedSemiModule m h μ} (hφ : E.φ = E'.φ) : E = E' := by
  have hA : E.A = E'.A := by rw [E.A_eq, E'.A_eq, hφ]
  cases E
  cases E'
  cases hA
  cases hφ
  rfl

/-- There are no extended semi-modules for `h = 0`. -/
theorem h_pos (E : ExtendedSemiModule m h μ) : 0 < h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · -- The semi-module is nonempty, but no sequence covers any of its elements.
    obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
    obtain ⟨a, ha⟩ := E.isNormalizedSemiModule.nonempty
    rw [← hseq.range_eq] at ha
    obtain ⟨⟨l, _⟩, _⟩ := ha
    exact l.elim0
  · exact hh

/-- On `A`, `φ` strictly increases from `a` to `a + h`. -/
theorem φ_lt_φ_add_h (ha : a ∈ E.A) : E.φ a < E.φ (a + h) := by
  have hle := E.φ_add_h a
  obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ha
  obtain ⟨k, hk⟩ := E.exists_φ_eq_coe (E.isNormalizedSemiModule.add_h_mem a ha)
  rw [hn, hk] at hle ⊢
  norm_cast at hle ⊢

/-- If every integer `≥ a` lies in `A`, then `φ a` is the `n` for which `a + m - n h` lies in the
residue basis. -/
theorem φ_eq_of_mem_residueBasis (ha : Set.Ici a ⊆ E.A) {n : ℕ}
    (hn : a + m - n * h ∈ residueBasis h E.A) : E.φ a = n := by
  have hA := E.isNormalizedSemiModule
  rw [E.φ_eq_semiModuleJump a ha, (semiModuleJump_eq_iff_mem_residueBasis E.h_pos
    hA.bddBelow hA.add_h_mem (hA.add_m_mem a (ha Set.self_mem_Ici))).mpr hn]

/-- Iterating `φ (a + h) ≥ φ a + 1`, `φ` rises by at least `k` from `a` to `a + k h`. -/
theorem φ_add_le_φ_add_mul (a : ℤ) (k : ℕ) : E.φ a + k ≤ E.φ (a + k * h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc E.φ a + ↑(k + 1) = E.φ a + k + 1 := by rw [Nat.cast_succ, add_assoc]
      _ ≤ E.φ (a + k * h) + 1 := by gcongr
      _ ≤ E.φ (a + k * h + h) := E.φ_add_h _
      _ = E.φ (a + ↑(k + 1) * h) := by push_cast; ring_nf

variable {E} in
/-- If `n ≤ φ a`, then `a + m - n h` lies in `A`. -/
theorem add_sub_mul_mem_of_le_φ {n : ℕ} (hn : n ≤ E.φ a) : a + m - n * h ∈ E.A := by
  have hA := E.isNormalizedSemiModule
  have ha : a ∈ E.A := E.φ_ne_bot_iff.mp (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot n) hn)
  exact (add_sub_mul_mem_iff_le_semiModuleJump E.h_pos hA.bddBelow hA.add_h_mem
    (hA.add_m_mem a ha) n).mpr (by exact_mod_cast hn.trans (E.φ_le_semiModuleJump a ha))

/-- If every integer `≥ a - h` lies in `A`, then `φ (a - h) + 1 = φ a`. -/
theorem φ_sub_h_add_one (hc : Set.Ici (a - h) ⊆ E.A) : E.φ (a - h) + 1 = E.φ a := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  have hjump := hA.semiModuleJump_add_h E.h_pos (hc (Set.self_mem_Ici (a := a - h)))
  rw [sub_add_cancel] at hjump
  rw [E.φ_eq_semiModuleJump _ hc,
    E.φ_eq_semiModuleJump _ ((Set.Ici_subset_Ici.mpr (by omega)).trans hc), hjump]
  norm_cast

/-- Every `a ∈ A` with `φ a < n` is `b + k h` with `b` in the residue basis and `k < n`. -/
private theorem setOf_mem_φ_lt_subset_image (n : ℕ) :
    {a | a ∈ E.A ∧ E.φ a < n} ⊆
      (fun p : ℤ × ℕ => p.1 + p.2 * h) '' (residueBasis h E.A ×ˢ Set.Iio n) := by
  rintro _ ⟨ha, hlt⟩
  obtain ⟨b, hb, k, rfl⟩ :=
    exists_mem_residueBasis_add_mul_eq E.h_pos E.isNormalizedSemiModule.bddBelow ha
  obtain ⟨n₀, hn₀⟩ := E.exists_φ_eq_coe (residueBasis_subset hb)
  have hle := E.φ_add_le_φ_add_mul b k
  rw [hn₀, ← Nat.cast_add] at hle
  have : n₀ + k < n := by exact_mod_cast hle.trans_lt hlt
  exact ⟨(b, k), ⟨hb, Set.mem_Iio.mpr (by omega)⟩, rfl⟩

/-- For each `x`, only finitely many `a ∈ A` have `φ a < x`. -/
theorem finite_setOf_mem_φ_lt (x : WithBot ℕ) : {a | a ∈ E.A ∧ E.φ a < x}.Finite := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    exact (((finite_residueBasis E.isNormalizedSemiModule.add_h_mem).prod
      (Set.finite_Iio n)).image _).subset (E.setOf_mem_φ_lt_subset_image n)

/-- The semi-module of an extended semi-module contains a half-line `[c, ∞)`, even if `m` is not
coprime to `h`: the decomposition into `h` sequences forces `A` to meet every residue class modulo
`h`. -/
theorem exists_Ici_subset : ∃ c : ℤ, Set.Ici c ⊆ E.A := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  have hh : (0 : ℤ) < h := by exact_mod_cast E.h_pos
  have hfin := finite_residueBasis hA.add_h_mem
  -- There are `∑ i, (n - μ i)` elements with `φ a < n = 1 + ∑ i, μ i`, and at most `n` in each
  -- residue class, so every residue class meets `A`.
  have hcard : h ≤ (residueBasis h E.A).ncard := by
    obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
    set n := 1 + ∑ i, μ i
    have hle := (hseq.encard_setOf_lt n).symm.trans_le
      ((Set.encard_le_encard (E.setOf_mem_φ_lt_subset_image n)).trans (Set.encard_image_le _ _))
    rw [← Nat.cast_sum, ← (hfin.prod (Set.finite_Iio n)).cast_ncard_eq, Nat.cast_le,
      Set.ncard_prod, Set.ncard_Iio, Nat.card_Iio] at hle
    have hsum : h * n ≤ ∑ i, (n - μ i) + ∑ i, μ i := by
      rw [← Finset.sum_add_distrib]
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun i ↦ n - μ i + μ i) n
        fun i _ ↦ by omega
    by_contra! hlt
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  have himage : (· % (h : ℤ)) '' residueBasis h E.A = Set.Ico 0 (h : ℤ) := by
    refine Set.eq_of_subset_of_ncard_le (Int.mapsTo_emod_Ico hh _).image_subset ?_
    rwa [(injOn_emod_residueBasis hA.add_h_mem).ncard_image, Set.ncard_Ico, Int.card_Ico,
      sub_zero, Int.toNat_natCast]
  obtain ⟨c, hc⟩ := hfin.bddAbove
  refine ⟨c, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hba⟩ := himage.superset ⟨Int.emod_nonneg a hh.ne', Int.emod_lt_of_pos a hh⟩
  exact mem_of_le_of_modEq hA.add_h_mem (residueBasis_subset hb) ((hc hb).trans ha) hba

/-- The entries of the tuple `μ` of an extended semi-module have sum `m`, for arbitrary `m` and
`h`. -/
theorem sum_eq (E : ExtendedSemiModule m h μ) : ∑ i, μ i = m := by
  have hA := E.isNormalizedSemiModule
  obtain ⟨c, hc⟩ := E.exists_Ici_subset
  obtain ⟨d, hd⟩ := hA.bddBelow
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨n, hn, hμ⟩ : ∃ n : ℕ, m + (c - d).toNat ≤ n ∧ ∀ i, μ i ≤ n :=
    ⟨m + (c - d).toNat + ∑ i, μ i, by omega, fun i ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)⟩
  have hnh := Nat.le_mul_of_pos_right n E.h_pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show m ≤ n * h by omega)
  have hct {a : ℤ} (ha : a ∈ E.A) : c ≤ a + t := by
    have := hd ha
    omega
  -- For large `n` and `t = n h - m`, the `a ∈ A` with `φ a < n` are those with `a - t ∉ A`, and
  -- there are `t` of them.
  have hset : {a | a ∈ E.A ∧ E.φ a < n} = residueBasis t E.A := by
    ext a
    rw [mem_residueBasis]
    refine and_congr_right fun ha ↦ ?_
    have hat : a - t = a + m - n * h := by
      have : (n * h : ℤ) = m + t := by exact_mod_cast ht
      omega
    rw [← not_le, not_iff_not, hat]
    refine ⟨add_sub_mul_mem_of_le_φ, fun h' ↦ ?_⟩
    rw [E.φ_eq_semiModuleJump a ((Set.Ici_subset_Ici.mpr (by have := hct h'; omega)).trans hc)]
    exact_mod_cast (add_sub_mul_mem_iff_le_semiModuleJump E.h_pos hA.bddBelow hA.add_h_mem
      (hA.add_m_mem a ha) n).mp h'
  have hcard := hseq.encard_setOf_lt n
  have hAt : ∀ a ∈ E.A, a + (t : ℤ) ∈ E.A := fun a ha ↦ hc (hct ha)
  rw [hset, ← (finite_residueBasis hAt).cast_ncard_eq,
    ncard_residueBasis_of_Ici_subset hA.bddBelow hAt hc, ← Nat.cast_sum, Nat.cast_inj] at hcard
  have hsum : ∑ i, (n - μ i) + ∑ i, μ i = n * h := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hμ i)]
    simp [mul_comm]
  omega

/-! ### Cyclic extended semi-modules -/

/-- An extended semi-module is *cyclic* when `φ` equals the jump `TauCeti.semiModuleJump` on all
of `A` ([Vie06, after Definition 3.4]). -/
def IsCyclic : Prop :=
  ∀ a ∈ E.A, E.φ a = semiModuleJump m h E.A a

/-- An extended semi-module is cyclic exactly when `φ` is the jump on all of `A`. -/
theorem isCyclic_iff : E.IsCyclic ↔ ∀ a ∈ E.A, E.φ a = semiModuleJump m h E.A a :=
  Iff.rfl

variable {E}

/-- On a cyclic extended semi-module, `φ` rises by exactly one from `a ∈ A` to `a + h`. -/
theorem IsCyclic.φ_add_h (hE : E.IsCyclic) (ha : a ∈ E.A) : E.φ (a + h) = E.φ a + 1 := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  rw [hE _ ha, hE _ (hA.add_h_mem _ ha),
    hA.semiModuleJump_add_h E.h_pos ha]
  norm_cast

/-- A cyclic extended semi-module is determined by its semi-module `A`. -/
theorem IsCyclic.ext {E' : ExtendedSemiModule m h μ} (hE : E.IsCyclic) (hE' : E'.IsCyclic)
    (hA : E.A = E'.A) : E = E' := by
  refine ExtendedSemiModule.ext (funext fun a => ?_)
  by_cases ha : a ∈ E.A
  · rw [hE _ ha, hE' _ (hA ▸ ha), hA]
  · rw [(E.φ_eq_bot_iff a).mpr ha, (E'.φ_eq_bot_iff a).mpr (hA ▸ ha)]

/-- In a decomposition of a cyclic extended semi-module, every sequence is an arithmetic
progression with difference `h`. -/
theorem IsCyclic.seq_succ (hE : E.IsCyclic) {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) (l : Fin h) (j : ℕ) :
    seq l (j + 1) = seq l j + h :=
  hseq.succ_eq l j (hE.φ_add_h (hseq.range_eq ▸ ⟨(l, j), rfl⟩))

/-- In a decomposition of a cyclic extended semi-module, the initial terms of the sequences are
exactly the elements of the residue basis of `A`. -/
theorem IsCyclic.range_seq_zero (hE : E.IsCyclic) {seq : Fin h → ℕ → ℤ}
    (hseq : IsSequenceDecomposition h μ E.A E.φ seq) :
    Set.range (seq · 0) = residueBasis h E.A := by
  ext b
  rw [mem_residueBasis, ← hseq.range_eq]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨⟨(l, 0), rfl⟩, ?_⟩
    -- `seq l 0 - h` would be followed by `seq l 0` in its own sequence.
    rintro ⟨⟨l', j⟩, hj⟩
    have := @hseq.injective (l', j + 1) (l, 0)
      (by simp only [hE.seq_succ hseq, hj, sub_add_cancel])
    simp at this
  · rintro ⟨⟨⟨l, j⟩, rfl⟩, hbh⟩
    rcases j with _ | j
    · exact ⟨l, rfl⟩
    · -- A later term of a sequence is `h` more than the previous one.
      exact absurd ⟨(l, j), by simp [hE.seq_succ hseq]⟩ hbh

/-- For `m` coprime to `h`, the tuple `μ` of a cyclic extended semi-module is a rearrangement of
the type `TauCeti.semiModuleType m h A` of its semi-module. -/
theorem IsCyclic.exists_perm_comp_eq_semiModuleType (hE : E.IsCyclic) (hmh : m.Coprime h) :
    ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h E.A := by
  -- The sequences of a decomposition start at the elements of the residue basis, which are the
  -- values of the cycle, and there `φ` is the jump.
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨e, he⟩ := hseq.exists_perm
  have hcyc := hA.bijOn_semiModuleCycle hmh
  -- Match each value of the cycle with the sequence starting there.
  have hstart (i : Fin h) : ∃ l, seq l 0 = semiModuleCycle m h E.A i := by
    rw [← Set.mem_range, hE.range_seq_zero hseq]
    exact hcyc.mapsTo i.isLt
  choose f hf using hstart
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext (hcyc.injOn i.isLt j.isLt (by rw [← hf, ← hf, hij]))
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).trans e,
    funext fun i => ?_⟩
  have := he (f i)
  rw [hf, hE _ (residueBasis_subset (hcyc.mapsTo i.isLt))] at this
  simpa [semiModuleType_apply] using (WithBot.coe_injective this).symm

open Classical in
/-- The cyclic extended semi-module of a normalized semi-module `A`, for `m` coprime to `0 < h`
and any rearrangement `μ` of the type of `A` ([Vie06, after Definition 3.4]): `φ` is the jump on
`A` and `⊥` off `A`, and the sequences are `bᵢ + hℕ` for the elements `bᵢ` of the cycle
`TauCeti.semiModuleCycle m h A`. -/
noncomputable def cyclic (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h)
    (hμ : ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A) : ExtendedSemiModule m h μ where
  A := A
  isNormalizedSemiModule := hA
  φ a := if a ∈ A then (semiModuleJump m h A a : WithBot ℕ) else ⊥
  φ_eq_bot_iff a := by split_ifs with ha <;> simp [ha]
  φ_add_h a := by
    split_ifs with ha ha'
    · rw [hA.semiModuleJump_add_h hh ha]
      norm_cast
    · exact absurd (hA.add_h_mem _ ha) ha'
    · simp
    · simp
  φ_le_semiModuleJump a ha := by simp [ha]
  φ_eq_semiModuleJump a ha := by simp [ha Set.self_mem_Ici]
  exists_isSequenceDecomposition := by
    have hbij := hA.toIsSemiModule.bijOn_semiModuleCycle_add_mul hh hmh
    have hmem (l : Fin h) (j : ℕ) : semiModuleCycle m h A l + j * h ∈ A :=
      hbij.mapsTo (Set.mem_univ (l, j))
    obtain ⟨e, he⟩ := hμ
    refine ⟨fun l j => semiModuleCycle m h A l + j * h,
      ⟨Set.injOn_univ.mp hbij.injOn, by rw [← Set.image_univ, hbij.image_eq],
        fun l j => ?_, fun l j _ => by push_cast; ring, fun l j hne => ?_,
        ⟨e, fun l => ?_⟩⟩⟩
    · have hsucc : semiModuleCycle m h A l + ↑(j + 1) * h =
          semiModuleCycle m h A l + j * h + h := by push_cast; ring
      simp only [hmem, ↓reduceIte]
      rw [hsucc, hA.semiModuleJump_add_h hh (hmem l j)]
      norm_cast
    · refine absurd ?_ hne
      simp only [hmem l j, hA.add_h_mem _ (hmem l j), ↓reduceIte]
      rw [hA.semiModuleJump_add_h hh (hmem l j)]
      norm_cast
    · have h0 := hmem l 0
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0 ⊢
      simp only [h0, ↓reduceIte, ← semiModuleType_apply, ← he, Function.comp_apply]

section cyclic

variable (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h)
  (hμ : ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A)

/-- The semi-module of the cyclic extended semi-module of `A` is `A`. -/
@[simp]
theorem cyclic_A : (cyclic hA hh hmh hμ).A = A :=
  (rfl)

/-- On `A`, the cyclic extended semi-module of `A` has `φ` equal to the jump. -/
@[simp]
theorem cyclic_φ_of_mem (ha : a ∈ A) : (cyclic hA hh hmh hμ).φ a = semiModuleJump m h A a := by
  simp [cyclic, ha]

/-- Off `A`, the cyclic extended semi-module of `A` has `φ` equal to `⊥`. -/
@[simp]
theorem cyclic_φ_of_notMem (ha : a ∉ A) : (cyclic hA hh hmh hμ).φ a = ⊥ := by
  simp [cyclic, ha]

/-- The cyclic extended semi-module of `A` is cyclic. -/
theorem isCyclic_cyclic : (cyclic hA hh hmh hμ).IsCyclic :=
  fun _ ha => cyclic_φ_of_mem hA hh hmh hμ ha

/-- A cyclic extended semi-module is the cyclic extended semi-module of its semi-module. -/
theorem IsCyclic.eq_cyclic (hE : E.IsCyclic) (hmh : m.Coprime h) :
    E = cyclic E.isNormalizedSemiModule E.h_pos hmh (hE.exists_perm_comp_eq_semiModuleType hmh) :=
  hE.ext (isCyclic_cyclic _ _ _ _) (cyclic_A _ _ _ _).symm

end cyclic

/-! ### Chart index sets -/

variable (E)

/-- The chart index set `V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}` of an extended
semi-module ([Vie06, (4.1)]). Its number of elements is the dimension of the stratum of `(A, φ)`
in the superbasic affine Deligne–Lusztig variety ([Vie06, Theorem 4.3]). -/
def chartIndices : Set (ℤ × ℤ) :=
  {p | p.1 ∈ E.A ∧ p.2 ∈ E.A ∧ p.1 < p.2 ∧ E.φ p.2 < E.φ p.1 ∧ E.φ (p.1 - h) < E.φ p.2}

/-- Membership in the chart index set. -/
@[simp, grind =]
theorem mem_chartIndices {p : ℤ × ℤ} :
    p ∈ E.chartIndices ↔
      p.1 ∈ E.A ∧ p.2 ∈ E.A ∧ p.1 < p.2 ∧ E.φ p.2 < E.φ p.1 ∧ E.φ (p.1 - h) < E.φ p.2 :=
  Iff.rfl

variable {E} in
/-- If `φ` rises by at most one from `a - h` to `a`, then no pair `(a, b)` is a chart index, as
there is no room for `φ b` between `φ (a - h)` and `φ a`. -/
theorem notMem_chartIndices_of_φ_le (ha : E.φ a ≤ E.φ (a - h) + 1) (b : ℤ) :
    (a, b) ∉ E.chartIndices := by
  rintro ⟨haA, hb, -, hba, hab⟩
  have hah : a - h ∈ E.A := by
    by_contra hah
    rw [(E.φ_eq_bot_iff _).mpr hah, WithBot.bot_add, le_bot_iff, E.φ_eq_bot_iff] at ha
    exact ha haA
  obtain ⟨k, hk⟩ := E.exists_φ_eq_coe hb
  obtain ⟨l, hl⟩ := E.exists_φ_eq_coe hah
  have := hba.trans_le ha
  rw [hl, hk] at this hab
  norm_cast at this hab
  omega

/-- For every `a` there are only finitely many `c` for which `(a, c)` is a chart index. -/
theorem finite_setOf_mk_mem_chartIndices (a : ℤ) : {c | (a, c) ∈ E.chartIndices}.Finite :=
  (E.finite_setOf_mem_φ_lt (E.φ a)).subset fun _ hc =>
    have := E.mem_chartIndices.mp hc
    ⟨this.2.1, this.2.2.2.1⟩

/-- If `A` contains the half-line `[c, ∞)`, the chart index set is finite. -/
theorem finite_chartIndices_of_Ici_subset (hc : Set.Ici c ⊆ E.A) : E.chartIndices.Finite := by
  -- The first coordinates lie in `A` below `c + h`, since beyond that `φ (a - h) + 1 = φ a` leaves
  -- no room for `φ b`, and for each first coordinate there are finitely many second coordinates.
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  obtain ⟨L, hL⟩ := hA.bddBelow
  refine ((Set.finite_Ico L (c + h)).biUnion fun a _ =>
    ((E.finite_setOf_mk_mem_chartIndices a).image (Prod.mk a))).subset ?_
  rintro ⟨a, b⟩ hab
  have ha := (E.mem_chartIndices.mp hab).1
  have hac : a < c + h := by
    by_contra hac
    exact notMem_chartIndices_of_φ_le
      (E.φ_sub_h_add_one ((Set.Ici_subset_Ici.mpr (by omega)).trans hc)).ge b hab
  exact Set.mem_biUnion (x := a) ⟨hL ha, hac⟩ ⟨b, hab, rfl⟩

/-- For `m` coprime to `h`, the chart index set of an extended semi-module is finite. -/
theorem finite_chartIndices (hmh : m.Coprime h) : E.chartIndices.Finite :=
  have ⟨_, hc⟩ := E.isNormalizedSemiModule.exists_Ici_subset hmh
  E.finite_chartIndices_of_Ici_subset hc

end ExtendedSemiModule

/-- For a normalized semi-module `A` with `m` coprime to `0 < h`, there is a cyclic extended
semi-module for `μ` with semi-module `A` exactly when `μ` is a rearrangement of the type of `A`;
it is then unique (`TauCeti.ExtendedSemiModule.IsCyclic.ext`). -/
theorem IsNormalizedSemiModule.exists_extendedSemiModule_isCyclic_iff
    (hA : IsNormalizedSemiModule m h A) (hh : 0 < h) (hmh : m.Coprime h) :
    (∃ E : ExtendedSemiModule m h μ, E.A = A ∧ E.IsCyclic) ↔
      ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A := by
  refine ⟨fun ⟨E, hEA, hE⟩ => hEA ▸ hE.exists_perm_comp_eq_semiModuleType hmh, fun hμ => ?_⟩
  exact ⟨.cyclic hA hh hmh hμ, ExtendedSemiModule.cyclic_A hA hh hmh hμ,
    ExtendedSemiModule.isCyclic_cyclic hA hh hmh hμ⟩

/-! ### Finiteness -/

namespace ExtendedSemiModule

/-- For a semi-module `A` that contains a half-line, only finitely many functions `φ` are `⊥`
exactly off `A`, bounded on `A` by the jump, and equal to the jump on every half-line in `A`. -/
private theorem finite_setOf_φ (hA : IsSemiModule m h A) (hc : Set.Ici c ⊆ A) :
    {φ : ℤ → WithBot ℕ | (∀ a, φ a = ⊥ ↔ a ∉ A) ∧ (∀ a ∈ A, φ a ≤ semiModuleJump m h A a) ∧
      ∀ a, Set.Ici a ⊆ A → φ a = semiModuleJump m h A a}.Finite := by
  -- Such a `φ` is determined by its values on the finite window between a lower bound of `A` and
  -- the start of a half-line in `A`, where each value is at most the jump.
  obtain ⟨L, hL⟩ := hA.bddBelow
  have : Finite (Set.Ico L c) := (Set.finite_Ico L c).to_subtype
  refine Set.Finite.of_finite_image (f := fun φ (a : Set.Ico L c) => φ a)
    ((Set.Finite.pi fun a : Set.Ico L c =>
      Set.finite_Iic (semiModuleJump m h A a : WithBot ℕ)).subset ?_) ?_
  · rintro _ ⟨φ, ⟨hbot, hle, -⟩, rfl⟩ a -
    by_cases ha : (a : ℤ) ∈ A
    · exact hle _ ha
    · simp [(hbot a).mpr ha]
  · rintro φ ⟨hbot, -, heq⟩ ψ ⟨hbot', -, heq'⟩ hφψ
    funext a
    by_cases hLa : L ≤ a
    · by_cases hac : a < c
      · exact congrFun hφψ ⟨a, hLa, hac⟩
      · have hIci : Set.Ici a ⊆ A := (Set.Ici_subset_Ici.mpr (not_lt.mp hac)).trans hc
        rw [heq a hIci, heq' a hIci]
    · have ha : a ∉ A := fun ha => hLa (hL ha)
      rw [(hbot a).mpr ha, (hbot' a).mpr ha]

end ExtendedSemiModule

/-- For `m` coprime to `h`, there are only finitely many extended semi-modules for `μ`. -/
theorem finite_extendedSemiModule (hmh : m.Coprime h) : Finite (ExtendedSemiModule m h μ) := by
  -- There are finitely many normalized semi-modules, and for each of them finitely many
  -- admissible `φ`.
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : IsEmpty (ExtendedSemiModule m 0 μ) := ⟨fun E => E.h_pos.ne' rfl⟩
    infer_instance
  have hfin : (Set.range (ExtendedSemiModule.φ (m := m) (μ := μ))).Finite :=
    ((finite_setOf_isNormalizedSemiModule hh hmh).biUnion fun A hA =>
      have ⟨_, hc⟩ := hA.exists_Ici_subset hmh
      ExtendedSemiModule.finite_setOf_φ hA.toIsSemiModule hc).subset <| by
      rintro _ ⟨E, rfl⟩
      exact Set.mem_biUnion E.isNormalizedSemiModule
        ⟨E.φ_eq_bot_iff, E.φ_le_semiModuleJump, E.φ_eq_semiModuleJump⟩
  have := hfin.to_subtype
  exact Finite.of_injective (Set.rangeFactorization _)
    fun E E' hEE' => ExtendedSemiModule.ext (congrArg Subtype.val hEE')

namespace ExtendedSemiModule

/-- There are finitely many integers in every half-line `[c, ∞)` at which `φ`, translated by any
fixed `d`, is less than `n`. -/
theorem finite_setOf_φ_sub_lt_inter_Ici (E : ExtendedSemiModule m h μ) (d c : ℤ) (n : WithBot ℕ) :
    ({a | E.φ (a - d) < n} ∩ Set.Ici c).Finite := by
  obtain ⟨c₀, hc₀⟩ := E.exists_Ici_subset
  refine (((E.finite_setOf_mem_φ_lt n).image (· + d)).union
    (Set.finite_Ico c (c₀ + d))).subset fun a ha ↦ ?_
  by_cases hac : a < c₀ + d
  · exact .inr ⟨ha.2, hac⟩
  · exact .inl ⟨a - d, ⟨hc₀ (Set.mem_Ici.mpr (by omega)), ha.1⟩, sub_add_cancel a d⟩

/-- An extended semi-module is determined by the numbers of integers `a ≥ c` at which `φ`,
translated by any fixed `d`, is less than `n`. -/
private theorem eq_of_forall_encard_eq {E E' : ExtendedSemiModule m h μ} (d : ℤ)
    (H : ∀ (c : ℤ) (n : ℕ), ({a | E'.φ (a - d) < n} ∩ Set.Ici c).encard =
      ({a | E.φ (a - d) < n} ∩ Set.Ici c).encard) : E' = E := by
  refine ExtendedSemiModule.ext (funext fun a ↦ eq_of_forall_le_iff fun n ↦ ?_)
  induction n with
  | bot => simp
  | coe n =>
    have hset := Set.eq_of_forall_encard_inter_Ici_eq
      (E.finite_setOf_φ_sub_lt_inter_Ici d · n) fun c ↦ (H c n).symm
    rw [← Nat.cast_withBot]
    simpa using (Set.ext_iff.mp hset (a + d)).not.symm

/-- If the semi-module of `E` contains `[c₀, ∞)`, then the numbers of integers `a ≥ c` with
`φ (a - d) = ⊥`, for finitely many `c`, determine it. -/
private theorem A_eq_of_forall_encard_eq {E E' : ExtendedSemiModule m h μ} {c₀ L : ℤ}
    (hc₀ : Set.Ici c₀ ⊆ E.A) (hL : L ∈ lowerBounds E.A) (d : ℤ)
    (H : ∀ c ∈ Set.Icc (L - h + d) (max (L - h) c₀ + d),
      ({a | E'.φ (a - d) < (0 : ℕ)} ∩ Set.Ici c).encard =
        ({a | E.φ (a - d) < (0 : ℕ)} ∩ Set.Ici c).encard) : E'.A = E.A := by
  have hmem (E : ExtendedSemiModule m h μ) (a : ℤ) : E.φ (a - d) < (0 : ℕ) ↔ a - d ∉ E.A := by
    rw [← E.φ_eq_bot_iff]
    induction E.φ (a - d) with
    | bot => simp
    | coe n => simp [← Nat.cast_withBot]
  -- Above `max (L - h) c₀ + d` both sets are empty.
  have hempty (c : ℤ) (hc : max (L - h) c₀ + d ≤ c) :
      {a | E.φ (a - d) < (0 : ℕ)} ∩ Set.Ici c = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun a ha ↦ (hmem E a).mp ha.1 (hc₀ ?_)
    have := Set.mem_Ici.mp ha.2
    exact Set.mem_Ici.mpr (by omega)
  have hempty' (c : ℤ) (hc : max (L - h) c₀ + d ≤ c) :
      {a | E'.φ (a - d) < (0 : ℕ)} ∩ Set.Ici c = ∅ := by
    have := H _ ⟨by omega, le_rfl⟩
    rw [hempty _ le_rfl, Set.encard_empty, Set.encard_eq_zero] at this
    exact Set.eq_empty_of_subset (Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr hc)) this
  -- So the two sets agree from `L - h + d` on.
  have hset := Set.eq_of_forall_encard_inter_Ici_eq
    (S := {a | E.φ (a - d) < (0 : ℕ)} ∩ Set.Ici (L - h + d))
    (T := {a | E'.φ (a - d) < (0 : ℕ)} ∩ Set.Ici (L - h + d))
    (fun c ↦ ((E.finite_setOf_φ_sub_lt_inter_Ici d c _).subset
      (Set.inter_subset_inter_left _ Set.inter_subset_left))) fun c ↦ by
    rw [Set.inter_assoc, Set.inter_assoc, Set.Ici_inter_Ici]
    rcases le_total (max (L - h) c₀ + d) (max (L - h + d) c) with hc | hc
    · rw [hempty _ hc, hempty' _ hc]
    · exact (H _ ⟨le_sup_left, hc⟩).symm
  have hiff (a : ℤ) (ha : L - h ≤ a) : a ∈ E'.A ↔ a ∈ E.A := by
    have := Set.ext_iff.mp hset (a + d)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hmem, add_sub_cancel_right, Set.mem_Ici,
      add_le_add_iff_right, ha, and_true] at this
    exact (not_iff_not.mp this).symm
  ext a
  rcases le_or_gt (L - h) a with ha | ha
  · exact hiff a ha
  · have hL' : L - h + h ∈ lowerBounds E'.A := mem_lowerBounds_of_forall_notMem_Ico E.h_pos
      E'.isNormalizedSemiModule.add_h_mem fun b hb hbE ↦ by
        have := hL ((hiff b hb.1).mp hbE)
        have := hb.2
        omega
    exact ⟨fun haE ↦ absurd (hL' haE) (by omega), fun haE ↦ absurd (hL haE) (by omega)⟩

/-- **Finitely many counts determine an extended semi-module.** There are finitely many pairs
`(c, n)` such that `E` is the only extended semi-module for `μ` with its numbers of integers `a ≥ c`
at which `φ`, translated by any fixed `d`, is less than `n`. -/
theorem exists_finite_forall_encard_eq_imp_eq (E : ExtendedSemiModule m h μ) (d : ℤ) :
    ∃ I : Set (ℤ × ℕ), I.Finite ∧ ∀ E' : ExtendedSemiModule m h μ,
      (∀ i ∈ I, ({a | E'.φ (a - d) < i.2} ∩ Set.Ici i.1).encard =
        ({a | E.φ (a - d) < i.2} ∩ Set.Ici i.1).encard) → E' = E := by
  obtain ⟨L, hL⟩ := E.isNormalizedSemiModule.bddBelow
  obtain ⟨c₀, hc₀⟩ := E.exists_Ici_subset
  -- Finitely many extended semi-modules have the same semi-module as `E`, and one count
  -- distinguishes each of the others from `E`.
  have hfin : {E' : ExtendedSemiModule m h μ | E'.A = E.A ∧ E' ≠ E}.Finite := by
    refine Set.Finite.of_finite_image ((finite_setOf_φ E.isNormalizedSemiModule.toIsSemiModule
      hc₀).subset ?_) fun E₁ _ E₂ _ h ↦ ExtendedSemiModule.ext h
    rintro _ ⟨E', ⟨hA, -⟩, rfl⟩
    exact hA ▸ ⟨E'.φ_eq_bot_iff, E'.φ_le_semiModuleJump, E'.φ_eq_semiModuleJump⟩
  have hne (E' : ExtendedSemiModule m h μ) (hE' : E' ≠ E) : ∃ i : ℤ × ℕ,
      ({a | E'.φ (a - d) < i.2} ∩ Set.Ici i.1).encard ≠
        ({a | E.φ (a - d) < i.2} ∩ Set.Ici i.1).encard := by
    by_contra! H
    exact hE' (eq_of_forall_encard_eq d fun c n ↦ H (c, n))
  choose! i hi using hne
  refine ⟨Set.Icc (L - h + d) (max (L - h) c₀ + d) ×ˢ {0} ∪ i '' {E' | E'.A = E.A ∧ E' ≠ E},
    ((Set.finite_Icc _ _).prod (Set.finite_singleton 0)).union (hfin.image i), fun E' H ↦ ?_⟩
  have hA := A_eq_of_forall_encard_eq hc₀ hL d fun c hc ↦ H (c, 0) (.inl ⟨hc, rfl⟩)
  by_contra hE'
  exact hi E' hE' (H _ (.inr ⟨E', ⟨hA, hE'⟩, rfl⟩))

end ExtendedSemiModule

end TauCeti
