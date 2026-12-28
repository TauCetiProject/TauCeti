/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Data.Setoid.Finite
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Setoid.Basic

/-!
# Equality patterns of pairs of tuples

The equality pattern of a pair of tuples `a : Fin k → β` and `b : Fin l → β` is the set partition
`Setoid.ker (Fin.append a b)` of `Fin (k + l)`: two positions lie in one block when the entries
there are equal. A partition is the pattern of some pair of tuples with values in `Fin n` exactly
when it has at most `n` blocks, and relabelling both tuples by one injective map of the values
keeps their pattern.

## Main declarations

* `TauCeti.exists_ker_append_eq_iff`: a partition of `Fin (k + l)` is the equality pattern of
  some pair of tuples with values in `Fin n` exactly when it has at most `n` blocks.
* `TauCeti.pairPattern`: the equality pattern of a pair of tuples with values in `Fin n`, as a
  partition with at most `n` blocks; every such partition arises (`TauCeti.pairPattern_surjective`).
* `Function.Injective.ker_append_comp`: relabelling both tuples by the same injective map does not
  change their equality pattern.
* `Setoid.ker_fin_two_eq_top_iff`, `Setoid.ker_fin_two_eq_bot_iff`: the equality pattern of a
  tuple of length two is the one-block partition when its entries agree and the partition into
  singletons when they differ; these are the only partitions of `Fin m` for `m ≤ 2`
  (`Setoid.eq_top_or_eq_bot_of_le_two`). For two tuples of length one this reads
  `Setoid.ker_append_fin_one_eq_top_iff` and `Setoid.ker_append_fin_one_eq_bot_iff`.
-/

public section

namespace TauCeti

/-- A set partition `γ` of `Fin (k + l)` is the equality pattern of some pair of an input tuple
and an output tuple with values in `Fin n` exactly when `γ` has at most `n` blocks. -/
theorem exists_ker_append_eq_iff {n k l : ℕ} {γ : Setoid (Fin (k + l))} :
    (∃ (a : Fin k → Fin n) (b : Fin l → Fin n), Setoid.ker (Fin.append a b) = γ) ↔
      Nat.card (Quotient γ) ≤ n := by
  have h := Setoid.exists_ker_eq_iff_card_quotient_le (β := Fin n) (r := γ)
  rw [Nat.card_fin] at h
  simp only [← h, (Fin.appendEquiv k l).surjective.exists (p := fun c ↦ Setoid.ker c = γ),
    Prod.exists, Fin.appendEquiv, Equiv.coe_fn_mk]

/-- The equality pattern `Setoid.ker (Fin.append a b)` of a pair of an input tuple `a` and an
output tuple `b` with values in `Fin n`, as a partition of `Fin (k + l)` with at most `n`
blocks. -/
def pairPattern {n k l : ℕ} (a : Fin k → Fin n) (b : Fin l → Fin n) :
    {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} :=
  ⟨Setoid.ker (Fin.append a b), exists_ker_append_eq_iff.mp ⟨a, b, rfl⟩⟩

/-- The partition underlying `TauCeti.pairPattern a b` is the kernel of `Fin.append a b`. -/
@[simp]
theorem coe_pairPattern {n k l : ℕ} (a : Fin k → Fin n) (b : Fin l → Fin n) :
    (pairPattern a b : Setoid (Fin (k + l))) = Setoid.ker (Fin.append a b) :=
  (rfl)

/-- Every partition of `Fin (k + l)` with at most `n` blocks is the equality pattern of some pair
of tuples with values in `Fin n`. -/
theorem pairPattern_surjective {n k l : ℕ} :
    Function.Surjective (Function.uncurry (pairPattern (n := n) (k := k) (l := l))) := fun γ ↦
  let ⟨a, b, h⟩ := exists_ker_append_eq_iff.mpr γ.property
  ⟨(a, b), Subtype.ext h⟩

end TauCeti

namespace Function.Injective

/-- Relabelling both tuples by the same injective map does not change their equality pattern. -/
theorem ker_append_comp {β γ : Type*} {k l : ℕ} {f : β → γ} (hf : Function.Injective f)
    (a : Fin k → β) (b : Fin l → β) :
    Setoid.ker (Fin.append (f ∘ a) (f ∘ b)) = Setoid.ker (Fin.append a b) := by
  rw [← Fin.comp_append, hf.ker_comp]

end Function.Injective

namespace Setoid

/-- The equality pattern of a tuple of length two is the one-block partition exactly when its two
entries agree. -/
theorem ker_fin_two_eq_top_iff {α : Type*} (c : Fin 2 → α) : ker c = ⊤ ↔ c 0 = c 1 := by
  simp [ker_eq_top_iff, Function.IsConst, Fin.forall_fin_two, eq_comm]

/-- The equality pattern of a tuple of length two is the partition into singletons exactly when its
two entries differ. -/
theorem ker_fin_two_eq_bot_iff {α : Type*} (c : Fin 2 → α) : ker c = ⊥ ↔ c 0 ≠ c 1 := by
  rw [ker_eq_bot_iff, Function.Injective]
  simp [Fin.forall_fin_two, eq_comm]

/-- The equality pattern of two tuples of length one is the one-block partition exactly when the
tuples are equal. -/
theorem ker_append_fin_one_eq_top_iff {α : Type*} (a b : Fin 1 → α) :
    ker (Fin.append a b) = ⊤ ↔ a = b := by
  rw [ker_fin_two_eq_top_iff, Fin.append_left_eq_cons]
  simp [funext_iff, Fin.forall_fin_one]

/-- The equality pattern of two tuples of length one is the partition into singletons exactly
when the tuples differ. -/
theorem ker_append_fin_one_eq_bot_iff {α : Type*} (a b : Fin 1 → α) :
    ker (Fin.append a b) = ⊥ ↔ a ≠ b := by
  rw [ker_fin_two_eq_bot_iff, Fin.append_left_eq_cons]
  simp [funext_iff, Fin.forall_fin_one]

/-- The only partitions of `Fin m` for `m ≤ 2` are the one-block partition and the partition into
singletons (which coincide for `m ≤ 1`). -/
theorem eq_top_or_eq_bot_of_le_two {m : ℕ} (hm : m ≤ 2) (r : Setoid (Fin m)) :
    r = ⊤ ∨ r = ⊥ := by
  rcases hm.lt_or_eq with hm | rfl
  · have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact .inr (eq_bot_iff.mpr fun a b _ ↦ Subsingleton.elim a b)
  · rw [← ker_mk_eq r, ker_fin_two_eq_top_iff, ker_fin_two_eq_bot_iff]
    exact em _

end Setoid
