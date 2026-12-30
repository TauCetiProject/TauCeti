/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Invertible
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Multiset.Range
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Permutation
import Mathlib.Order.Interval.Finset.Nat

/-!
# Multisets of values indexed by `Fin n`, and the cardinality of `Fin n` as a unit

The multiset of values of a family `i ↦ g i` indexed by `Fin n`, through the coercion to `ℕ`, is
the image of `Multiset.range n` under `g` (`Fin.univ_val_map_eq_map_range`). This is the multiset
analogue of `Fin.prod_univ_eq_prod_range`, and lets a statement about a family indexed by `Fin n`
be compared with one about an initial segment of `ℕ` without passing through lists. The multiset
of values of a family indexed by `Fin (m + n)` splits into those of its first `m` and its last `n`
entries (`Fin.univ_val_map_add`), the multiset analogue of `Fin.sum_univ_add`. A pair has multiset
of values `{a, b}` exactly when it is `![a, b]` or `![b, a]` (`Fin.univ_val_map_eq_pair_iff`). The
final segments `{i : Fin n | k ≤ i}` have `n - k` elements (`Fin.card_filter_le_val`), and the
elements of `Fin (n + 1)` satisfying a predicate are counted by splitting off the last index
(`Fin.card_filter_univ_castSucc`). So appending an entry to a tuple enlarges the fibre over that
entry by one (`Fin.card_fiber_snoc`). A filtered count over `S : Finset (Fin (n + 1))` splits at the
index `0` (`Finset.card_filter_eq_ite_add_card_filter_succ`).

If the cast of `n` is a unit, so is the cast of the cardinality of `Fin n`
(`TauCeti.isUnit_card_fin_of_isUnit`). In a group with zero, for nonempty `Fin n`, it suffices
that the cast of `n` is nonzero whenever `n` is nonzero (`TauCeti.isUnit_card_fin`).
The nonzero cast condition for the cardinality follows from that for `n`
(`TauCeti.neZero_card_fin`). This also gives invertibility in a group with zero
(`TauCeti.invertibleCardFin`).
-/

public section

open Finset

namespace Fin

/-- The multiset of values `g i` for `i : Fin n` is the image of `Multiset.range n` under `g`. -/
theorem univ_val_map_eq_map_range {α : Type*} (g : ℕ → α) (n : ℕ) :
    Finset.univ.val.map (fun i : Fin n ↦ g i) = (Multiset.range n).map g := by
  rw [← Finset.range_val, ← Nat.Iio_eq_range, ← map_valEmbedding_univ, Finset.map_val,
    Multiset.map_map]
  simp only [Function.comp_def, Fin.valEmbedding_apply]

/-- The multiset of values of a family indexed by `Fin (m + n)` is the sum of those of its first
`m` and its last `n` entries. -/
theorem univ_val_map_add {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    Finset.univ.val.map f = Finset.univ.val.map (fun i : Fin m ↦ f (i.castAdd n)) +
      Finset.univ.val.map (fun j : Fin n ↦ f (j.natAdd m)) := by
  simp [univ_val_map, List.ofFn_add, castAdd]

/-- A pair `f : Fin 2 → α` has multiset of values `{a, b}` exactly when it is `![a, b]` or
`![b, a]`. -/
theorem univ_val_map_eq_pair_iff {α : Type*} {f : Fin 2 → α} {a b : α} :
    Finset.univ.val.map f = {a, b} ↔ f = ![a, b] ∨ f = ![b, a] := by
  have h : ({a, b} : Multiset α) = ([a, b] : List α) := by simp [← Multiset.cons_coe]
  simp [h, univ_val_map, List.ofFn_succ, List.perm_pair, funext_iff, forall_fin_two]

/-- In `Fin n`, the number of elements `i` with `k ≤ i` is `n - k`. -/
theorem card_filter_le_val (n k : ℕ) : #{i : Fin n | k ≤ (i : ℕ)} = n - k := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => (i : ℕ) < k)
  rw [card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
    Finset.filter_congr (q := fun i : Fin n => k ≤ (i : ℕ)) (fun i _ => by omega)] at h
  omega

/-- In `Fin n`, the number of elements `i` with `n ≤ i + k` is `min n k`. -/
theorem card_filter_le_val_add (n k : ℕ) : #{i : Fin n | n ≤ (i : ℕ) + k} = min n k := by
  rw [Finset.filter_congr (q := fun i : Fin n => n - k ≤ (i : ℕ)) (fun i _ => by omega),
    card_filter_le_val]
  omega

/-- The number of elements of `Fin (n + 1)` satisfying `p` is the number of `x : Fin n` with
`p x.castSucc`, plus `1` if `p (Fin.last n)` holds. -/
theorem card_filter_univ_castSucc {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p] :
    #{x | p x} = #{x : Fin n | p x.castSucc} + if p (last n) then 1 else 0 := by
  rw [univ_castSuccEmb, filter_cons, apply_ite Finset.card, card_cons, filter_map, card_map]
  have hfilter : univ.filter (p ∘ castSuccEmb) =
      univ.filter (fun x : Fin n => p x.castSucc) :=
    filter_congr fun x _ => (congrArg p (castSuccEmb_apply x)).to_iff
  rw [hfilter]
  split_ifs <;> simp

/-- Appending `c` to a tuple `g` adds one to the size of the fibre over `c`, and does not change the
sizes of the other fibres. -/
theorem card_fiber_snoc {β : Type*} [DecidableEq β] {n : ℕ} (g : Fin n → β) (b c : β) :
    Nat.card {i // Fin.snoc (α := fun _ => β) g c i = b} =
      Nat.card {i // g i = b} + if c = b then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_univ_castSucc,
    snoc_castSucc, snoc_last]

/-- Split a filtered count over `S : Finset (Fin (n + 1))` at the index `0`. -/
theorem _root_.Finset.card_filter_eq_ite_add_card_filter_succ {n : ℕ} (S : Finset (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) [DecidablePred P] :
    #{t ∈ S | P t} =
      (if 0 ∈ S ∧ P 0 then 1 else 0) + #{t ∈ ({t | t.succ ∈ S} : Finset (Fin n)) | P t.succ} := by
  conv_lhs => rw [← filter_univ_mem S]
  rw [filter_filter, card_filter_univ_succ', filter_filter]

end Fin

namespace TauCeti

/-- A unit cast of `n` gives a unit cast of the cardinality of `Fin n`. -/
theorem isUnit_card_fin_of_isUnit {R : Type*} [Monoid R] [NatCast R] {n : ℕ}
    (h : IsUnit (n : R)) : IsUnit (Fintype.card (Fin n) : R) := by
  simpa only [Fintype.card_fin] using h

/-- If the rank is invertible whenever it is nonzero, then the cardinality of a nonempty `Fin n`
is a unit. -/
theorem isUnit_card_fin {K : Type*} [GroupWithZero K] [NatCast K] {n : ℕ}
    (hn : n ≠ 0 → (n : K) ≠ 0) : Nonempty (Fin n) → IsUnit (Fintype.card (Fin n) : K) :=
  fun h => by
  rw [Fintype.card_fin, isUnit_iff_ne_zero]
  exact hn (Fin.pos_iff_nonempty.mpr h).ne'

/-- A nonzero cast of `n` gives a nonzero cast of the cardinality of `Fin n`. -/
instance neZero_card_fin (K : Type*) [NatCast K] [Zero K] (n : ℕ) [NeZero (n : K)] :
    NeZero (Fintype.card (Fin n) : K) := by
  rw [Fintype.card_fin]
  infer_instance

/-- The cast of the cardinality of `Fin n` is invertible when the cast of `n` is nonzero. -/
instance invertibleCardFin (K : Type*) [GroupWithZero K] [NatCast K] (n : ℕ) [NeZero (n : K)] :
    Invertible (Fintype.card (Fin n) : K) :=
  invertibleOfNonzero (by simpa only [Fintype.card_fin] using NeZero.ne (n : K))

end TauCeti
