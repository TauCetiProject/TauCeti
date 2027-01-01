/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Order.Interval.Set.Fin
import TauCeti.Data.Fin.SuccAbove

/-!
# Insertions and appends in tuples

The positions `k.castSucc` and `k.succ` of `Fin (m + 1)` are adjacent: each one skips the other
to land on `k` (`Fin.succAbove_castSucc_self`, `Fin.succAbove_succ_self`). This file reads off
the entry of an insertion at one of them in the other position, and compares updating the two
insertions there. It also shows how `Fin.snoc` interacts with reindexing along a map extended to
send the last position to the last position. The image of an initial segment under `Fin.cons`
is obtained by inserting the first entry into the corresponding image for the tail.
Dropping the first entries of a tuple corresponds to `List.drop` on its list of entries.
Inserting an entry commutes with dropping the first or last entry away from the insertion
(`Fin.tail_insertNth_succ`, `Fin.init_insertNth_castSucc`) and with contracting two adjacent
entries away from it (`Fin.contractNth_castSucc_castSucc_insertNth_succ`,
`Fin.contractNth_succ_castSucc_insertNth_castSucc`). A deletion commutes with an insertion in
another position, and for an associative operation two contractions of adjacent entries commute.
A tuple of length three is determined by its three entries. Two injective tuples of length at least
three have a common position at which they avoid two given values
(`Function.Injective.exists_ne_and_ne`). A tuple in a sum type that starts on the left and ends on
the right steps from left to right, and does so exactly once if it never steps back from right to
left. Finally, a tuple can be built by finite dependent choice, each entry chosen relative to the
set of the earlier ones.

## Main results

* `Fin.insertNth_castSucc_apply_succ` and `Fin.insertNth_succ_apply_castSucc`: after inserting at
  one of two adjacent positions, the other position holds the `k`-th entry of the tuple.
* `Fin.update_insertNth_castSucc`: inserting at `k.castSucc` and updating `k.succ` is inserting at
  `k.succ` and updating `k.castSucc`.
* `Fin.snoc_comp_snoc_castSucc_comp`: reindexing along `g` and then appending agrees with
  appending and then reindexing along the extension of `g` that fixes the last position.
* `Fin.tail_contractNth_succ`, `Fin.init_contractNth_castSucc`: contracting two adjacent entries
  away from the first (last) one commutes with dropping the first (last) entry.
* `Fin.snoc_comp_swap_castSucc`: exchanging two entries other than the last one commutes with
  appending.
* `Fin.cons_comp_swap_succ`: exchanging two entries other than the first one commutes with
  prepending.
* `Fin.tail_tail_comp_swap_zero_one`: exchanging the first two entries leaves
  `Fin.tail (Fin.tail a)` unchanged.
* `Fin.tail_apply_zero`: the first entry of the tail is the second entry of the tuple.
* `Fin.tail_snoc`: dropping the first entry commutes with appending a last one.
* `Fin.snoc_const_succ`: a constant tuple of length `n + 1` with an entry appended is the constant
  tuple of length `n` with the same entry appended and the constant prepended.
* `Fin.tail_single_zero`, `Fin.tail_single_succ`: dropping the first entry of `Pi.single i x`
  gives the zero tuple for `i = 0` and `Pi.single j x` for `i = j.succ`.
* `Fin.snoc_tail_comp_rev`: appending the first entry to the reversed tail reverses the tuple.
* `Fin.contractNth_castSucc_comp_rev`: contracting two adjacent entries commutes with reversing
  the tuple, up to reversing the operation.
* `Fin.init_comp_rev`: dropping the last entry of the reversed tuple is reversing the tail.
* `Fin.init_cons`: dropping the last entry commutes with prepending a first one.
* `Fin.existsUnique_last_eq_and_forall_castSucc_eq`: a reverse recurrence has exactly one solution
  with a given last entry.
* `Fin.snoc_self_zero_succ`: in `q 0, …, q n, q 0`, the entry after the `i`-th is `q (i + 1)`.
* `Fin.forall_snoc_eq_iff_snoc_eq`: appending one entry to each of two tuples gives the same
  equality pattern exactly when the old patterns agree and the new entries repeat the same
  positions.
* `Fin.tail_comp_castAdd`, `Fin.tail_comp_natAdd`, `Fin.init_comp_castAdd` and
  `Fin.init_comp_natAdd`: restricting a tuple after dropping an endpoint.
* `Fin.init_comp_cast_castAdd`, `Fin.tail_comp_cast_natAdd` and
  `Fin.apply_cast_castAdd_last`: comparing the two splits at adjacent positions.
* `Fin.update_append_castAdd`, `Fin.update_append_natAdd`: updating an entry of `Fin.append u v`
  updates the corresponding entry of `u` or of `v`.
* `Fin.append_comp_swap_castAdd`, `Fin.append_comp_swap_natAdd`: exchanging two entries of
  `Fin.append u v` exchanges the corresponding entries of `u` or of `v`.
* `Fin.comp_append`, `Fin.comp_append_comp_cast`, `Fin.comp_cast_comp_cast`: postcomposing an
  appended (or casted appended) tuple with a function, and collapsing nested `Fin.cast`
  precompositions.
* `Fin.append_comp_finAddFlip`: exchanging the two blocks of an appended tuple.
* `Fin.append_apply_cast`: the entries of an appended tuple read through a cast of the index.
* `Fin.append_comp_finSumFinEquiv`, `Fin.sumElim_comp_finSumFinEquiv_symm`: converting between
  `Fin.append` and `Sum.elim` across `finSumFinEquiv`.
* `Fin.append_single_zero`, `Fin.append_zero_single`: padding `Pi.single` on the right or left by
  `0` reindexes `Pi.single` by `Fin.castAdd` or `Fin.natAdd`.
* `Fin.append_inj`: `Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v'`.
* `Fin.append_zero_zero`, `Fin.append_eq_zero_iff`: the concatenation of two tuples is zero
  exactly when both tuples are zero.
* `Fin.contractNth_zero_cons`, `Fin.contractNth_succ_cons`: contracting entries of a tuple
  `Fin.cons x a`.
* `Fin.contractNth_castSucc_castSucc_snoc`, `Fin.contractNth_castSucc_last_snoc`: contracting
  entries of a tuple `Fin.snoc a x`.
* `Fin.init_contractNth_castSucc_last`: contracting the last two entries and dropping the last
  one drops the last two entries.
* `Fin.contractNth_last`: contracting at the last position drops the last entry.
* `Fin.contractNth_castSucc_castSucc_apply_last` and `Fin.contractNth_castSucc_last_apply_last`:
  the last entry of a contraction.
* `Fin.contractNth_castSucc_eq_update_removeNth_succ`: contracting the entries `j` and `j + 1`
  is deleting entry `j + 1` and then overwriting entry `j` by the contraction.
* `Fin.update_removeNth_succ_eq_removeNth_castSucc`: deleting entry `j + 1` and then overwriting
  entry `j` by the deleted entry is deleting entry `j`.
* `Fin.contractNth_castSucc_eq_removeNth_succ_of_apply_succ_eq_one`,
  `Fin.contractNth_castSucc_eq_removeNth_castSucc_of_apply_castSucc_eq_one`: multiplying two
  adjacent entries one of which is `1` deletes that entry.
* `Fin.contractNth_castSucc_const`: contracting two adjacent entries of a constant tuple.
* `Fin.contractNth_castSucc_insertNth_castSucc`: inserting an entry before entry `j` and
  contracting the two overwrites entry `j` by the contraction.
* `Fin.contractNth_castSucc_window_apply`: contracting two adjacent entries inside a window of
  consecutive entries is contracting them in the whole tuple.
* `Fin.contractNth_castSucc_castAdd_apply_castAdd`, `Fin.contractNth_castSucc_castAdd_apply_natAdd`,
  `Fin.contractNth_castSucc_natAdd_apply_castAdd`, `Fin.contractNth_castSucc_natAdd_apply_natAdd`:
  contracting inside one of the two blocks of a tuple of length `p + q + 1` contracts inside that
  block and leaves the other block unchanged.
* `Fin.insertNth_apply_zero_of_ne_zero`, `Fin.insertNth_apply_last_of_ne_last`: inserting away
  from the first (last) position keeps the first (last) entry.
* `Fin.insertNth_apply_of_ne_fin_two`: in a pair, inserting at one position puts the single entry
  of the tuple at the other one.
* `Fin.contractNth_castSucc_insertNth_succ_castSucc`: contracting the two steps of a path that
  meet at an inserted vertex.
* `Fin.removeNth_succ_cons`: deleting an entry of `Fin.cons x a` other than the first deletes
  the corresponding entry of `a`.
* `Fin.removeNth_comp`: deleting an entry commutes with applying a function to every entry.
* `Fin.removeNth_succAbove_insertNth`: deleting entry `j` after inserting at `j.succAbove i` is
  inserting at `i` after deleting entry `i.predAbove j`.
* `Fin.contractNth_contractNth`: for an associative operation, two contractions of adjacent
  entries commute, up to reindexing.
* `Set.image_comp_addNat_succ`: on sets of tuples, dropping the first `n + 1` entries is dropping
  the first entry and then the first `n` of the remaining ones.
* `Fin.insertNth_one_ne_zero`: inserting the entry `1` gives a nonzero tuple.
* `Fin.injective_apply_zero_one_two`: a tuple of length three is determined by its entries.
* `Fin.injective_comp_succAbove_of_eq` and `Fin.range_comp_succAbove_of_eq`: if `b p = b q`,
  deleting the entry at `p` or at `q` gives an injective tuple in the same cases, and does not
  change the set of entries.
* `Fin.exists_isLeft_castSucc_and_isRight_succ`: a tuple in `α ⊕ β` from the left summand to the
  right one steps from left to right somewhere.
* `Fin.exists_isRight_castSucc_and_isLeft_succ_or_monotone`: a tuple in `α ⊕ β` either steps from
  right to left somewhere or never leaves the right summand once it has entered it.
* `Fin.existsUnique_isLeft_castSucc_and_isRight_succ`: a tuple in `α ⊕ β` from the left summand to
  the right one that never steps back steps from left to right exactly once.
* `Fin.insertNth_comp_succAbove_eq_comp_swap`: inserting `f i.castSucc` at `i.succ.succ` and
  deleting `i.castSucc.castSucc` swaps the entries of `f` at `i.castSucc` and `i.succ`.
* `Fin.ofFn_drop_eq_drop_ofFn`: dropping the first `s` entries of a tuple is `List.drop s` of
  its list of entries.
* `Fin.exists_tuple_forall_image_Iio`: finite dependent choice, building a tuple each of whose
  entries is chosen relative to the set of the earlier entries.
* `Fin.range_fin_two`: the range of a pair `u : Fin 2 → α` is `{u 0, u 1}`.
-/

public section

namespace Fin

variable {m : ℕ} {α : Sort*}

/-- After inserting at `k.castSucc`, the next position `k.succ` holds the `k`-th entry. -/
@[simp]
theorem insertNth_castSucc_apply_succ (k : Fin m) (u : α) (y : Fin m → α) :
    (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ = y k := by
  rw [← succAbove_castSucc_self, insertNth_apply_succAbove]

/-- After inserting at `k.succ`, the previous position `k.castSucc` holds the `k`-th entry. -/
@[simp]
theorem insertNth_succ_apply_castSucc (k : Fin m) (v : α) (y : Fin m → α) :
    (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc = y k := by
  rw [← succAbove_succ_self, insertNth_apply_succAbove]

/-- Two insertions at adjacent positions agree away from those positions. -/
theorem update_insertNth_castSucc (k : Fin m) (y : Fin m → α) (u v : α) :
    Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v =
      Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u := by
  have hk : k.castSucc ≠ k.succ := castSucc_lt_succ.ne
  ext l
  rcases lt_trichotomy l k.castSucc with h | rfl | h
  · rw [Function.update_of_ne (h.trans castSucc_lt_succ).ne, Function.update_of_ne h.ne,
      insertNth_apply_below h, insertNth_apply_below (h.trans castSucc_lt_succ)]
    simp
  · simp [hk]
  rcases eq_or_lt_of_le (castSucc_lt_iff_succ_le.1 h) with h' | h'
  · subst h'; simp [hk.symm]
  · rw [Function.update_of_ne h'.ne', Function.update_of_ne h.ne', insertNth_apply_above h,
      insertNth_apply_above h']
    simp

/-- Appending `z` to `c` and reindexing along the extension of `g` that sends the last position
to the last position is the same as appending `z` to `c ∘ g`. -/
theorem snoc_comp_snoc_castSucc_comp {n : ℕ} (c : Fin n → α) (z : α) (g : Fin m → Fin n) :
    snoc c z ∘ snoc (castSucc ∘ g) (last n) = snoc (c ∘ g) z := by
  funext i
  exact lastCases (by simp) (fun j => by simp) i

/-- Exchanging the entries `j` and `k` of `Fin.snoc c z` is appending `z` to `c` with the entries
`j` and `k` exchanged. -/
theorem snoc_comp_swap_castSucc {n : ℕ} (c : Fin n → α) (z : α) (j k : Fin n) :
    snoc c z ∘ Equiv.swap j.castSucc k.castSucc = snoc (c ∘ Equiv.swap j k) z := by
  funext i
  refine lastCases ?_ (fun i ↦ ?_) i
  · simp [Equiv.swap_apply_of_ne_of_ne, (castSucc_lt_last j).ne.symm, (castSucc_lt_last k).ne.symm]
  · rw [Function.comp_apply, ← (castSucc_injective n).map_swap j k i]
    simp

/-- Exchanging the entries `j.succ` and `k.succ` of `Fin.cons z c` is prepending `z` to `c` with
the entries `j` and `k` exchanged. -/
theorem cons_comp_swap_succ {n : ℕ} (z : α) (c : Fin n → α) (j k : Fin n) :
    cons z c ∘ Equiv.swap j.succ k.succ = cons z (c ∘ Equiv.swap j k) := by
  funext i
  refine cases ?_ (fun i ↦ ?_) i
  · simp [Equiv.swap_apply_of_ne_of_ne, (succ_ne_zero j).symm, (succ_ne_zero k).symm]
  · rw [Function.comp_apply, ← (succ_injective n).map_swap j k i]
    simp

/-- Swapping the first two entries of a tuple of length at least two leaves `Fin.tail (Fin.tail a)`
unchanged. -/
@[simp]
theorem tail_tail_comp_swap_zero_one {n : ℕ} (a : Fin (n + 2) → α) :
    tail (tail (a ∘ Equiv.swap 0 1)) = tail (tail a) :=
  funext fun r => by
    simp [tail, Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _) (succ_succ_ne_one r)]

/-- The first entry of the tail of `a` is the entry of `a` in position `1`. -/
@[simp]
theorem tail_apply_zero {n : ℕ} {α : Fin (n + 2) → Sort*} (a : ∀ i, α i) : tail a 0 = a 1 :=
  rfl

/-- Dropping the first entry of `Fin.snoc a x` is appending `x` to the tail of `a`. -/
theorem tail_snoc {n : ℕ} (a : Fin (n + 1) → α) (x : α) :
    tail (snoc a x : Fin (n + 2) → α) = snoc (tail a) x := by
  conv_lhs => rw [← cons_self_tail a, ← cons_snoc_eq_snoc_cons, tail_cons]

/-- The tuple `a, …, a, b` with `n + 1` entries `a` is `a` followed by the tuple `a, …, a, b` with
`n` entries `a`. -/
theorem snoc_const_succ (a b : α) (n : ℕ) :
    (snoc (fun _ : Fin (n + 1) => a) b : Fin (n + 2) → α) =
      cons a (snoc (fun _ : Fin n => a) b) := by
  rw [cons_snoc_eq_snoc_cons]
  congr 1
  funext i
  exact cases rfl (fun _ => rfl) i

/-- Dropping the first entry of `Pi.single 0 x` leaves the zero tuple. -/
@[simp]
theorem tail_single_zero {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, Zero (β i)] (x : β 0) :
    tail (Pi.single 0 x) = 0 := by
  ext j
  simp [tail_def, succ_ne_zero]

/-- Dropping the first entry of `Pi.single j.succ x` gives `Pi.single j x`. -/
@[simp]
theorem tail_single_succ {n : ℕ} {β : Fin (n + 1) → Type*} [∀ i, Zero (β i)] (j : Fin n)
    (x : β j.succ) : tail (Pi.single j.succ x) = Pi.single j x := by
  ext i
  rcases eq_or_ne i j with rfl | h
  · simp [tail_def]
  · simp [tail_def, h]

/-- Appending the first entry of `a` to its reversed tail is reversing `a`. -/
theorem snoc_tail_comp_rev {α : Type*} {n : ℕ} (a : Fin (n + 1) → α) :
    snoc (tail a ∘ rev) (a 0) = a ∘ rev := by
  rw [← cons_comp_rev, cons_self_tail]

/-- Reversing `a` and dropping the last entry is reversing the tail of `a`. -/
theorem init_comp_rev {α : Type*} {n : ℕ} (a : Fin (n + 1) → α) :
    init (a ∘ rev) = tail a ∘ rev := by
  funext i
  simp [init, tail, rev_castSucc]

/-- Dropping the last entry of `Fin.cons z a` is prepending `z` to `Fin.init a`. -/
@[simp]
theorem init_cons {n : ℕ} (z : α) (a : Fin (n + 1) → α) :
    init (cons z a : Fin (n + 2) → α) = cons z (init a) := by
  funext k
  cases k using cases <;> simp [init]

/-- Closing a tuple up with its first entry: the entry of `q 0, …, q n, q 0` after the `i`-th is
`q (i + 1)`, with `q n` followed by `q 0`. -/
theorem snoc_self_zero_succ {n : ℕ} (q : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (snoc q (q 0) : Fin (n + 2) → α) i.succ = q (i + 1) := by
  induction i using lastCases with
  | last => rw [succ_last, snoc_last, last_add_one]
  | cast j => rw [succ_castSucc, snoc_castSucc, coeSucc_eq_succ]

/-- Appending one entry to each of two tuples gives the same equality pattern exactly when the
old patterns agree and the new entries repeat the same positions. -/
theorem forall_snoc_eq_iff_snoc_eq {β : Sort*} {n : ℕ} {a : Fin n → α} {b : Fin n → β} {x : α}
    {y : β} :
    (∀ i j, (snoc a x : Fin (n + 1) → α) i = (snoc a x : Fin (n + 1) → α) j ↔
      (snoc b y : Fin (n + 1) → β) i = (snoc b y : Fin (n + 1) → β) j) ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ ∀ i, a i = x ↔ b i = y := by
  simp only [Fin.forall_fin_succ', snoc_castSucc, snoc_last, eq_comm (a := x), eq_comm (a := y),
    iff_self, and_true]
  exact ⟨fun h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩,
    fun h => ⟨fun i => ⟨h.1 i, h.2 i⟩, h.2⟩⟩

/-- The first block after dropping the first entry is the tail of the enlarged first block. -/
theorem tail_comp_castAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    (fun i : Fin p ↦ tail a (castAdd q i)) =
      tail (fun i : Fin (p + 1) ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (castAdd q i))) :=
  rfl

/-- Dropping the first entry shifts the start of the final block by one. -/
theorem tail_comp_natAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    (fun j : Fin q ↦ tail a (natAdd p j)) =
      (fun j : Fin q ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (natAdd (p + 1) j))) :=
  funext fun j ↦ congrArg a (Fin.ext (by simp [Nat.add_right_comm]))

/-- Dropping the last entry leaves the first block unchanged. -/
theorem init_comp_castAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    (fun i : Fin p ↦ init a (castAdd q i)) =
      (fun i : Fin p ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (castAdd (q + 1) i))) :=
  rfl

/-- The final block after dropping the last entry is the init of the enlarged final block. -/
theorem init_comp_natAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    (fun j : Fin q ↦ init a (natAdd p j)) =
      init (fun j : Fin (q + 1) ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (natAdd p j))) :=
  rfl

/-- Dropping the last entry of the first block moves the split one step to the left. -/
theorem init_comp_cast_castAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    init (fun i : Fin (p + 1) ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (castAdd q i))) =
      (fun i : Fin p ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (castAdd (q + 1) i))) :=
  rfl

/-- Dropping the first entry of the final block moves the split one step to the right. -/
theorem tail_comp_cast_natAdd {p q : ℕ} (a : Fin (p + q + 1) → α) :
    tail (fun j : Fin (q + 1) ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (natAdd p j))) =
      (fun j : Fin q ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (natAdd (p + 1) j))) :=
  funext fun j ↦ congrArg a (Fin.ext (by simp; omega))

/-- The last entry of the enlarged first block is the first entry of the enlarged final block. -/
theorem apply_cast_castAdd_last {p q : ℕ} (a : Fin (p + q + 1) → α) :
    a (Fin.cast (Nat.add_right_comm p 1 q) (castAdd q (last p))) =
      a (Fin.cast (Nat.add_assoc p q 1).symm (natAdd p 0)) :=
  congrArg a (Fin.ext (by simp))

/-- Updating `Fin.append u v` at a position of `u` is appending the updated `u` to `v`. -/
@[simp]
theorem update_append_castAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin m) (a : α) :
    Function.update (append u v) (castAdd n i) a = append (Function.update u i a) v :=
  funext fun j ↦ addCases (fun j ↦ by simp [Function.update_apply])
    (fun j ↦ by
      rw [Function.update_of_ne fun h ↦ by simp [Fin.ext_iff] at h; omega]
      simp) j

/-- Updating `Fin.append u v` at a position of `v` is appending `u` to the updated `v`. -/
@[simp]
theorem update_append_natAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin n) (a : α) :
    Function.update (append u v) (natAdd m i) a = append u (Function.update v i a) :=
  funext fun j ↦ addCases (fun j ↦ by
      rw [Function.update_of_ne fun h ↦ by simp [Fin.ext_iff] at h; omega]
      simp)
    (fun j ↦ by simp [Function.update_apply]) j

/-- Exchanging two entries of `Fin.append u v` at positions of `u` is appending `v` to `u` with
those entries exchanged. -/
theorem append_comp_swap_castAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (j k : Fin m) :
    append u v ∘ Equiv.swap (castAdd n j) (castAdd n k) = append (u ∘ Equiv.swap j k) v :=
  funext fun i ↦ addCases
    (fun i ↦ by rw [Function.comp_apply, ← (castAdd_injective m n).map_swap j k i]; simp)
    (fun i ↦ by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by simp [Fin.ext_iff] at h; omega) (fun h ↦ by simp [Fin.ext_iff] at h; omega)]
      simp) i

/-- Exchanging two entries of `Fin.append u v` at positions of `v` is prepending `u` to `v` with
those entries exchanged. -/
theorem append_comp_swap_natAdd {n : ℕ} (u : Fin m → α) (v : Fin n → α) (j k : Fin n) :
    append u v ∘ Equiv.swap (natAdd m j) (natAdd m k) = append u (v ∘ Equiv.swap j k) :=
  funext fun i ↦ addCases
    (fun i ↦ by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by simp [Fin.ext_iff] at h; omega) (fun h ↦ by simp [Fin.ext_iff] at h; omega)]
      simp)
    (fun i ↦ by rw [Function.comp_apply, ← (natAdd_injective n m).map_swap j k i]; simp) i

/-- Postcomposing `Fin.append u v` with `f` appends `f ∘ u` and `f ∘ v`. -/
theorem comp_append {β : Sort*} {n : ℕ} (f : α → β) (u : Fin m → α) (v : Fin n → α) :
    f ∘ append u v = append (f ∘ u) (f ∘ v) :=
  funext fun i ↦ addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Postcomposing a casted appended tuple `Fin.append u v ∘ Fin.cast h` with `f` appends `f ∘ u`
and `f ∘ v` with the same cast. -/
theorem comp_append_comp_cast {β : Sort*} {n k : ℕ} (f : α → β) (u : Fin m → α) (v : Fin n → α)
    (h : k = m + n) :
    f ∘ (append u v ∘ Fin.cast h) = append (f ∘ u) (f ∘ v) ∘ Fin.cast h := by
  rw [← Function.comp_assoc, comp_append]

/-- The entries of `Fin.append u v`, read through a cast `Fin k → Fin (m + n)` of the index: the
first `m` are those of `u` and the remaining ones those of `v`. -/
theorem append_apply_cast {n k : ℕ} (u : Fin m → α) (v : Fin n → α) (h : k = m + n) (i : Fin k) :
    append u v (Fin.cast h i) = if hi : (i : ℕ) < m then u ⟨i, hi⟩ else v ⟨i - m, by omega⟩ := by
  subst h
  rw [Fin.cast_eq_self]
  split_ifs with hi
  · exact append_left u v ⟨i, hi⟩
  · rw [← append_right u v ⟨i - m, by omega⟩]
    congr 1
    ext
    simp only [natAdd_mk]
    omega

/-- Precomposing a tuple with two `Fin.cast` maps precomposes with the composite cast. -/
theorem comp_cast_comp_cast {k n : ℕ} (u : Fin n → α) (h₁ : k = m) (h₂ : m = n) :
    (u ∘ Fin.cast h₂) ∘ Fin.cast h₁ = u ∘ Fin.cast (h₁.trans h₂) :=
  rfl

/-- Exchanging the two blocks of an appended tuple appends the tuples in the opposite order. -/
@[simp]
theorem append_comp_finAddFlip {n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Fin.append u v ∘ finAddFlip = Fin.append v u := by
  ext i
  refine addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

/-- Reindexing `Fin.append u v` along `finSumFinEquiv` gives `Sum.elim u v`. -/
theorem append_comp_finSumFinEquiv {n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    (append u v : Fin (m + n) → α) ∘ finSumFinEquiv = Sum.elim u v :=
  Fin.append_comp_sumElim

/-- Reindexing `Sum.elim u v` along `finSumFinEquiv.symm` gives `Fin.append u v`. -/
theorem sumElim_comp_finSumFinEquiv_symm {n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Sum.elim u v ∘ finSumFinEquiv.symm = append u v := by
  rw [← append_comp_finSumFinEquiv u v, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]

/-- Padding `Pi.single i a` on the right with `0` gives `Pi.single (Fin.castAdd n i) a`. -/
@[simp]
theorem append_single_zero {α : Type*} [Zero α] {m n : ℕ} (i : Fin m) (a : α) :
    append (Pi.single i a) (0 : Fin n → α) = Pi.single (castAdd n i) a := by
  funext k
  refine addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · simp [Pi.single_apply]
  · rw [append_right, Pi.zero_apply, Pi.single_apply, ite_eq_right]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega

/-- Padding `Pi.single i a` on the left with `0` gives `Pi.single (Fin.natAdd m i) a`. -/
@[simp]
theorem append_zero_single {α : Type*} [Zero α] {m n : ℕ} (i : Fin n) (a : α) :
    append (0 : Fin m → α) (Pi.single i a) = Pi.single (natAdd m i) a := by
  funext k
  refine addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · rw [append_left, Pi.zero_apply, Pi.single_apply, ite_eq_right]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · simp [Pi.single_apply]

/-- Two concatenated tuples are equal exactly when their left parts and their right parts are
equal. -/
@[simp]
theorem append_inj {α : Type*} {n : ℕ} {u u' : Fin m → α} {v v' : Fin n → α} :
    append u v = append u' v' ↔ u = u' ∧ v = v' :=
  ((appendEquiv m n).apply_eq_iff_eq (x := (u, v)) (y := (u', v'))).trans Prod.ext_iff

/-- The concatenation of two zero tuples is zero. -/
@[simp]
theorem append_zero_zero {α : Type*} [Zero α] {n : ℕ} :
    append (0 : Fin m → α) (0 : Fin n → α) = 0 :=
  funext fun i ↦ addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- The concatenation of two tuples is zero exactly when both tuples are zero. -/
@[simp]
theorem append_eq_zero_iff {α : Type*} [Zero α] {n : ℕ} {u : Fin m → α} {v : Fin n → α} :
    append u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← append_zero_zero (m := m) (n := n), append_inj]

section ContractNth

variable {n : ℕ} (op : α → α → α)

/-- Contracting two adjacent entries after the first commutes with dropping the first entry. -/
theorem tail_contractNth_succ (j : Fin (n + 1)) (a : Fin (n + 2) → α) :
    tail (contractNth j.succ op a) = contractNth j op (tail a) := by
  funext k
  simp only [tail, contractNth, val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
    succ_castSucc]

/-- Contracting two adjacent entries before the last commutes with dropping the last entry. -/
theorem init_contractNth_castSucc (j : Fin (n + 1)) (a : Fin (n + 2) → α) :
    init (contractNth j.castSucc op a) = contractNth j op (init a) := by
  funext k
  simp only [init, contractNth, val_castSucc, succ_castSucc]

/-- Contracting the first two entries of `Fin.cons x a` combines `x` with the first entry of `a`
under `op`. -/
theorem contractNth_zero_cons (x : α) (a : Fin (n + 1) → α) :
    contractNth 0 op (cons x a) = cons (op x (a 0)) (tail a) := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Contracting two entries of `Fin.cons x a` other than the first contracts `a`. -/
theorem contractNth_succ_cons (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    contractNth j.succ op (cons x a) = cons x (contractNth j op a) := by
  rw [← cons_self_tail (contractNth j.succ op (cons x a)), tail_contractNth_succ, tail_cons,
    contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos _), castSucc_zero, cons_zero]

/-- Contracting the last two entries and dropping the last one drops the last two entries. -/
theorem init_contractNth_castSucc_last (a : Fin (n + 2) → α) :
    init (contractNth (last n).castSucc op a) = init (init a) := by
  funext k
  simp only [init, contractNth, val_castSucc, val_last, k.is_lt, ↓reduceIte]

/-- Contracting at the last position, which has no successor, drops the last entry. -/
@[simp]
theorem contractNth_last (a : Fin (n + 1) → α) : contractNth (last n) op a = init a := by
  funext k
  rw [contractNth_apply_of_lt _ _ _ _ (by simp), init]

/-- A contraction not involving the last entry keeps the last entry. -/
@[simp]
theorem contractNth_castSucc_castSucc_apply_last (j : Fin n) (a : Fin (n + 2) → α) :
    contractNth j.castSucc.castSucc op a (last n) = a (last (n + 1)) := by
  rw [contractNth_apply_of_gt _ _ _ _ (by simp [j.isLt]), succ_last]

/-- Contracting the last two entries makes their product the last entry. -/
@[simp]
theorem contractNth_castSucc_last_apply_last (a : Fin (n + 2) → α) :
    contractNth (last n).castSucc op a (last n) = op (a (last n).castSucc) (a (last (n + 1))) := by
  rw [contractNth_apply_of_eq _ _ _ _ (by simp), succ_last]

/-- Contracting two entries of `Fin.snoc a x` other than the last contracts `a`. -/
theorem contractNth_castSucc_castSucc_snoc (j : Fin n) (a : Fin (n + 1) → α) (x : α) :
    contractNth j.castSucc.castSucc op (snoc a x) = snoc (contractNth j.castSucc op a) x := by
  rw [← snoc_init_self (contractNth j.castSucc.castSucc op (snoc a x)),
    init_contractNth_castSucc, init_snoc, contractNth_castSucc_castSucc_apply_last, snoc_last]

/-- Contracting the last two entries of `Fin.snoc a x` combines the last entry of `a` with `x`
under `op`. -/
theorem contractNth_castSucc_last_snoc (a : Fin (n + 1) → α) (x : α) :
    contractNth (last n).castSucc op (snoc a x) = snoc (init a) (op (a (last n)) x) := by
  rw [← snoc_init_self (contractNth (last n).castSucc op (snoc a x)),
    init_contractNth_castSucc_last, init_snoc, contractNth_castSucc_last_apply_last,
    snoc_castSucc, snoc_last]

/-- Contracting the entries `j` and `j + 1` is deleting entry `j + 1` and then overwriting
entry `j` by the contraction. -/
theorem contractNth_castSucc_eq_update_removeNth_succ (j : Fin (n + 1)) (a : Fin (n + 2) → α) :
    contractNth j.castSucc op a =
      Function.update (removeNth j.succ a) j (op (a j.castSucc) (a j.succ)) := by
  funext k
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · rw [Function.update_of_ne hkj.ne, contractNth_apply_of_lt _ _ _ _ hkj, removeNth_apply,
      succAbove_of_castSucc_lt _ _ (by simpa using hkj.le)]
  · rw [Function.update_self, contractNth_apply_of_eq _ _ _ _ rfl]
  · rw [Function.update_of_ne hkj.ne', contractNth_apply_of_gt _ _ _ _ hkj, removeNth_apply,
      succAbove_of_lt_succ _ _ (by simpa using hkj)]

/-- Contracting two adjacent entries of a constant tuple overwrites one entry of the shorter
constant tuple by the contraction. -/
theorem contractNth_castSucc_const (j : Fin n) (x : α) :
    contractNth j.castSucc op (fun _ => x) = Function.update (fun _ => x) j (op x x) := by
  funext k
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · rw [Function.update_of_ne hkj.ne, contractNth_apply_of_lt _ _ _ _ hkj]
  · rw [Function.update_self, contractNth_apply_of_eq _ _ _ _ rfl]
  · rw [Function.update_of_ne hkj.ne', contractNth_apply_of_gt _ _ _ _ hkj]

/-- Swapping the adjacent entries selected by a contraction with a commutative operation
leaves the contracted tuple unchanged. -/
theorem contractNth_castSucc_comp_swap (hcomm : ∀ x y : α, op x y = op y x)
    (j : Fin n) (a : Fin (n + 1) → α) :
    contractNth j.castSucc op (a ∘ Equiv.swap j.castSucc j.succ) =
      contractNth j.castSucc op a := by
  funext k
  rcases lt_trichotomy k j with h | rfl | h
  · have h₁ : k.castSucc ≠ j.castSucc := by
      exact fun he ↦ h.ne (Fin.castSucc_injective _ he)
    have h₂ : k.castSucc ≠ j.succ := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hk : (k : ℕ) < (j.castSucc : ℕ) := h
    simp only [Fin.contractNth_apply_of_lt _ _ _ _ hk, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · have hk : (k : ℕ) = (k.castSucc : ℕ) := rfl
    simp only [Fin.contractNth_apply_of_eq _ _ _ _ hk, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hcomm]
  · have h₁ : k.succ ≠ j.castSucc := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have h₂ : k.succ ≠ j.succ := by
      exact fun he ↦ h.ne' (Fin.succ_injective _ he)
    have hk : (j.castSucc : ℕ) < (k : ℕ) := h
    simp only [Fin.contractNth_apply_of_gt _ _ _ _ hk, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Reversing a tuple turns the contraction of its entries `j` and `j + 1` by `op` into the
contraction of the entries `rev j` and `rev j + 1` of the reversed tuple by the opposite
operation. -/
theorem contractNth_castSucc_comp_rev (j : Fin n) (a : Fin (n + 1) → α) :
    contractNth j.castSucc op a ∘ rev =
      contractNth (rev j).castSucc (fun x y => op y x) (a ∘ rev) := by
  funext k
  have hk := k.isLt
  have hj := j.isLt
  rcases lt_trichotomy (k : ℕ) (n - 1 - j) with h | h | h
  · rw [Function.comp_apply, contractNth_apply_of_gt _ _ _ _ (by simp; omega),
      contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp; omega))
  · rw [Function.comp_apply, contractNth_apply_of_eq _ _ _ _ (by simp; omega),
      contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
    exact congrArg₂ (fun i i' => op (a i) (a i')) (Fin.ext (by simp)) (Fin.ext (by simp; omega))
  · rw [Function.comp_apply, contractNth_apply_of_lt _ _ _ _ (by simp; omega),
      contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp))

/-- Inserting `x` at `j.castSucc` and then contracting the entries `j` and `j + 1` overwrites
entry `j` of the tuple by `op x (a j)`. -/
theorem contractNth_castSucc_insertNth_castSucc (j : Fin n) (x : α) (a : Fin n → α) :
    contractNth j.castSucc op (insertNth (α := fun _ => α) j.castSucc x a) =
      Function.update a j (op x (a j)) := by
  funext k
  rcases eq_or_ne k j with rfl | h
  · rw [contractNth_apply_of_eq _ _ _ _ rfl, insertNth_apply_same, insertNth_castSucc_apply_succ,
      Function.update_self]
  · rw [contractNth_apply_of_ne _ _ _ _ (val_ne_of_ne h).symm, insertNth_apply_succAbove,
      Function.update_of_ne h]

/-- Contracting two adjacent entries inside a window `a x, …, a (x + c)` of consecutive entries
of a tuple is contracting them in the whole tuple. -/
theorem contractNth_castSucc_window_apply {m c : ℕ} (a : Fin (m + 1) → α) {x : ℕ}
    (hxc : x + c ≤ m) (j l : Fin c) :
    contractNth j.castSucc op (fun l : Fin (c + 1) => a ⟨x + l, by have := l.isLt; omega⟩) l =
      contractNth (⟨x + j, by have := j.isLt; omega⟩ : Fin m).castSucc op a
        ⟨x + l, by have := l.isLt; omega⟩ := by
  rcases lt_trichotomy (l : ℕ) j with hl | hl | hl
  · rw [contractNth_apply_of_lt _ _ _ _ (by simpa using hl),
      contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp))
  · rw [contractNth_apply_of_eq _ _ _ _ (by simpa using hl),
      contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
    simp only [val_castSucc, val_succ]
    exact congrArg₂ op (congrArg a (Fin.ext rfl)) (congrArg a (Fin.ext (by simp; omega)))
  · rw [contractNth_apply_of_gt _ _ _ _ (by simpa using hl),
      contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
    exact congrArg a (Fin.ext (by simp; omega))

/-- Contracting two adjacent entries among the first `p + 1` entries of a tuple of length
`p + q + 1` and reading off one of the first `p` entries is contracting them in the first
`p + 1` entries. -/
theorem contractNth_castSucc_castAdd_apply_castAdd {p q : ℕ} (a : Fin (p + q + 1) → α)
    (i k : Fin p) :
    contractNth (castAdd q i).castSucc op a (castAdd q k) =
      contractNth i.castSucc op
        (fun k : Fin (p + 1) ↦ a (Fin.cast (Nat.add_right_comm p 1 q) (castAdd q k))) k := by
  have := contractNth_castSucc_window_apply op a (x := 0) (c := p) (by omega) i k
  simp only [Nat.zero_add] at this
  exact this.symm

/-- Contracting two adjacent entries among the first `p + 1` entries of a tuple of length
`p + q + 1` leaves its last `q` entries unchanged. -/
theorem contractNth_castSucc_castAdd_apply_natAdd {p q : ℕ} (a : Fin (p + q + 1) → α)
    (i : Fin p) (j : Fin q) :
    contractNth (castAdd q i).castSucc op a (natAdd p j) =
      a (Fin.cast (Nat.add_right_comm p 1 q) (natAdd (p + 1) j)) := by
  rw [contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
  exact congrArg a (Fin.ext (by simp; omega))

/-- Contracting two adjacent entries among the last `q + 1` entries of a tuple of length
`p + q + 1` leaves its first `p` entries unchanged. -/
theorem contractNth_castSucc_natAdd_apply_castAdd {p q : ℕ} (a : Fin (p + q + 1) → α)
    (j : Fin q) (k : Fin p) :
    contractNth (natAdd p j).castSucc op a (castAdd q k) =
      a (Fin.cast (Nat.add_assoc p q 1).symm (castAdd (q + 1) k)) := by
  rw [contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
  exact congrArg a (Fin.ext (by simp))

/-- Contracting two adjacent entries among the last `q + 1` entries of a tuple of length
`p + q + 1` and reading off one of the last `q` entries is contracting them in the last
`q + 1` entries. -/
theorem contractNth_castSucc_natAdd_apply_natAdd {p q : ℕ} (a : Fin (p + q + 1) → α)
    (j l : Fin q) :
    contractNth (natAdd p j).castSucc op a (natAdd p l) =
      contractNth j.castSucc op
        (fun l : Fin (q + 1) ↦ a (Fin.cast (Nat.add_assoc p q 1).symm (natAdd p l))) l :=
  (contractNth_castSucc_window_apply op a (x := p) le_rfl j l).symm

end ContractNth

/-- Deleting an entry before the last commutes with appending a last entry. -/
theorem removeNth_castSucc_snoc {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → α) (x : α) :
    removeNth (α := fun _ => α) i.castSucc (snoc a x) = snoc (removeNth i a) x := by
  funext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [removeNth_apply, succAbove_ne_last_last i.castSucc_lt_last.ne]
  · simp [removeNth_apply, castSucc_succAbove_castSucc]

/-- Deleting entry `j + 1` and then overwriting entry `j` by the deleted entry is deleting
entry `j`. -/
theorem update_removeNth_succ_eq_removeNth_castSucc {n : ℕ} (j : Fin (n + 1))
    (a : Fin (n + 2) → α) :
    Function.update (removeNth j.succ a) j (a j.succ) = removeNth j.castSucc a := by
  funext k
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · rw [Function.update_of_ne hkj.ne, removeNth_apply, removeNth_apply,
      succAbove_of_castSucc_lt _ _ (by simpa using hkj.le),
      succAbove_of_castSucc_lt _ _ (by simpa using hkj)]
  · rw [Function.update_self, removeNth_apply, succAbove_castSucc_self]
  · rw [Function.update_of_ne hkj.ne', removeNth_apply, removeNth_apply,
      succAbove_of_lt_succ _ _ (by simpa using hkj),
      succAbove_of_le_castSucc _ _ (by simpa using hkj.le)]

/-- If entry `j + 1` is `1`, multiplying the entries `j` and `j + 1` is deleting entry `j + 1`. -/
theorem contractNth_castSucc_eq_removeNth_succ_of_apply_succ_eq_one {M : Type*} [MulOneClass M]
    {n : ℕ} {j : Fin (n + 1)} {a : Fin (n + 2) → M} (ha : a j.succ = 1) :
    contractNth j.castSucc (· * ·) a = removeNth j.succ a := by
  rw [contractNth_castSucc_eq_update_removeNth_succ, ha, mul_one, Function.update_eq_self_iff,
    removeNth_apply, succAbove_succ_self]

/-- If entry `j` is `1`, multiplying the entries `j` and `j + 1` is deleting entry `j`. -/
theorem contractNth_castSucc_eq_removeNth_castSucc_of_apply_castSucc_eq_one {M : Type*}
    [MulOneClass M] {n : ℕ} {j : Fin (n + 1)} {a : Fin (n + 2) → M} (ha : a j.castSucc = 1) :
    contractNth j.castSucc (· * ·) a = removeNth j.castSucc a := by
  rw [contractNth_castSucc_eq_update_removeNth_succ, ha, one_mul,
    update_removeNth_succ_eq_removeNth_castSucc]

/-- Inserting at a position other than the first keeps the first entry. -/
@[simp]
theorem insertNth_apply_zero_of_ne_zero {β : Type*} {n : ℕ} {p : Fin (n + 2)} (hp : p ≠ 0)
    (v : β) (x : Fin (n + 1) → β) : insertNth (α := fun _ => β) p v x 0 = x 0 := by
  rw [← succAbove_ne_zero_zero hp, insertNth_apply_succAbove]

/-- Inserting at a position other than the last keeps the last entry. -/
@[simp]
theorem insertNth_apply_last_of_ne_last {β : Type*} {n : ℕ} {p : Fin (n + 2)}
    (hp : p ≠ last (n + 1)) (v : β) (x : Fin (n + 1) → β) :
    insertNth (α := fun _ => β) p v x (last (n + 1)) = x (last n) := by
  rw [← succAbove_ne_last_last hp, insertNth_apply_succAbove]

/-- In a pair, inserting at one position puts the single entry of the tuple at the other one. -/
theorem insertNth_apply_of_ne_fin_two {β : Type*} {i j : Fin 2} (h : i ≠ j) (v : β)
    (x : Fin 1 → β) : insertNth (α := fun _ => β) i v x j = x 0 := by
  obtain ⟨k, rfl⟩ := exists_succAbove_eq h.symm
  rw [insertNth_apply_succAbove, Subsingleton.elim k 0]

/-- **Contracting along a path with an inserted vertex.** Let `f k` be a function of the two
endpoints of the `k`-th step of a path. Along the path obtained from `x` by inserting `v` after
`xₗ`, contracting the steps `l` and `l + 1` gives the entries `f ((l + 1).succAbove k)` read
along `x`, except in position `l`, which holds `op (f l xₗ v) (f (l + 1) v xₗ₊₁)`. -/
theorem contractNth_castSucc_insertNth_succ_castSucc {β γ : Sort*} {n : ℕ} (op : γ → γ → γ)
    (l : Fin n) (f : Fin (n + 1) → β → β → γ) (x : Fin (n + 1) → β) (v : β) :
    contractNth l.castSucc op (fun k => f k
        (insertNth (α := fun _ => β) l.succ.castSucc v x k.castSucc)
        (insertNth (α := fun _ => β) l.succ.castSucc v x k.succ)) =
      Function.update (fun k => f (l.succ.succAbove k) (x k.castSucc) (x k.succ)) l
        (op (f l.castSucc (x l.castSucc) v) (f l.succ v (x l.succ))) := by
  funext k
  rcases lt_trichotomy k l with h | rfl | h
  · rw [contractNth_apply_of_lt _ _ _ _ h, Function.update_of_ne h.ne,
      succAbove_of_castSucc_lt _ _ (by simpa using h.le)]
    have h₁ : k.castSucc.castSucc < l.succ.castSucc := lt_def.mpr (by simp; omega)
    have h₂ : k.succ.castSucc < l.succ.castSucc := lt_def.mpr (by simp; omega)
    rw [← succAbove_of_castSucc_lt _ _ h₁, succ_castSucc k, ← succAbove_of_castSucc_lt _ _ h₂,
      insertNth_apply_succAbove, insertNth_apply_succAbove]
  · rw [contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self]
    have h₁ : k.castSucc.castSucc < k.succ.castSucc := lt_def.mpr (by simp)
    rw [← succAbove_of_castSucc_lt _ _ h₁, succ_castSucc k,
      ← succAbove_of_le_castSucc k.succ.castSucc k.succ le_rfl, insertNth_apply_same,
      insertNth_apply_succAbove, insertNth_apply_succAbove]
  · rw [contractNth_apply_of_gt _ _ _ _ h, Function.update_of_ne h.ne',
      succAbove_of_le_castSucc _ _ (by simpa using h)]
    have h₁ : l.succ.castSucc ≤ k.castSucc.castSucc := le_def.mpr (by simp; omega)
    have h₂ : l.succ.castSucc ≤ k.succ.castSucc := le_def.mpr (by simp; omega)
    rw [← succ_castSucc k, ← succAbove_of_le_castSucc _ _ h₁, ← succAbove_of_le_castSucc _ _ h₂,
      insertNth_apply_succAbove, insertNth_apply_succAbove]

/-- Deleting an entry of `Fin.cons x a` other than the first deletes the corresponding entry
of `a`. -/
theorem removeNth_succ_cons {n : ℕ} (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    removeNth j.succ (cons x a : Fin (n + 2) → α) = cons x (removeNth j a) := by
  funext k
  cases k using Fin.cases <;> simp [removeNth_apply]

/-- Deleting an entry commutes with applying a function to every entry of a tuple. -/
theorem removeNth_comp {β : Sort*} (h : α → β) {n : ℕ} (i : Fin (n + 1))
    (v : Fin (n + 1) → α) : (i.removeNth fun k ↦ h (v k)) = fun k ↦ h (i.removeNth v k) :=
  (rfl)

/-- The image of the first `n + 1` entries of a prepended tuple consists of its first entry
and the image of the first `n` entries of its tail. -/
@[simp]
theorem image_cons_le_eq_insert {α : Type*} {n : ℕ} (x : α) (p : Fin m → α) :
    Fin.cons x p '' {index | (index : ℕ) ≤ n} =
      insert x (p '' {index | (index : ℕ) < n}) := by
  ext element
  simp [Set.mem_image, Fin.exists_fin_succ, eq_comm, Nat.add_one_le_iff]

/-- Forgetting the first `n + 1` coordinates amounts to forgetting coordinate `0` and then the first
`n` of the remaining coordinates. -/
theorem _root_.Set.image_comp_addNat_succ {α : Type*} {n : ℕ} (C : Set (Fin (m + (n + 1)) → α)) :
    (fun z ↦ z ∘ (addNat · (n + 1))) '' C =
      (fun z : Fin (m + n) → α ↦ z ∘ (addNat · n)) '' (tail '' C) := by
  rw [Set.image_image]
  refine Set.image_congr fun z _ ↦ funext fun i ↦ ?_
  have hi : i.addNat (n + 1) = (i.addNat n).succ := Fin.ext (by simp [Nat.add_assoc])
  -- `Fin.tail` is stated for tuples of length `m + n + 1`, which is `m + (n + 1)` by definition.
  have htail (w : Fin (m + n + 1) → α) (j : Fin (m + n)) : w j.succ = tail w j := by
    rw [tail_def]
  exact (congrArg z hi).trans (htail z _)

/-- Inserting the entry `1` into a tuple gives a tuple that does not vanish. -/
theorem insertNth_one_ne_zero {α : Type*} [Zero α] [One α] [NeZero (1 : α)] {n : ℕ}
    (i : Fin (n + 1)) (z : Fin n → α) : insertNth (α := fun _ ↦ α) i 1 z ≠ 0 :=
  fun h ↦ one_ne_zero (α := α) (by simpa using congr_fun h i)

/-- A tuple of length three is determined by its three entries. -/
theorem injective_apply_zero_one_two {α : Type*} :
    Function.Injective fun x : Fin 3 → α ↦ (x 0, x 1, x 2) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  funext m
  match m with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2

/-- For two injective tuples `s` and `t` of length at least three and two values `a` and `b`, some
position holds an entry of `s` other than `a` and an entry of `t` other than `b`. -/
theorem _root_.Function.Injective.exists_ne_and_ne {α β : Type*} {n : ℕ} {s : Fin n → α}
    {t : Fin n → β} (hs : Function.Injective s) (ht : Function.Injective t) (hn : 2 < n) (a : α)
    (b : β) : ∃ i, s i ≠ a ∧ t i ≠ b := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, hia, hib⟩ :=
    exists_ne_and_ne_of_two_lt (Function.invFun s a) (Function.invFun t b) hn
  exact ⟨i, fun h ↦ hia (h ▸ (Function.leftInverse_invFun hs i).symm),
    fun h ↦ hib (h ▸ (Function.leftInverse_invFun ht i).symm)⟩

/-- If deleting the entry at `q` leaves an injective tuple, two positions other than `q` holding
the same entry are equal. -/
theorem eq_of_injective_comp_succAbove {n : ℕ} {b : Fin (n + 1) → α} {q : Fin (n + 1)}
    (hq : Function.Injective (b ∘ q.succAbove)) {i j : Fin (n + 1)} (hi : i ≠ q) (hj : j ≠ q)
    (h : b i = b j) : i = j := by
  obtain ⟨i, rfl⟩ := exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := exists_succAbove_eq hj
  exact congrArg _ (hq h)

/-- If `b p = b q`, deleting the entry at `p` leaves an injective tuple exactly when
deleting the entry at `q` does. -/
theorem injective_comp_succAbove_of_eq {n : ℕ} {b : Fin (n + 1) → α} {p q : Fin (n + 1)}
    (h : b p = b q) (hp : Function.Injective (b ∘ p.succAbove)) :
    Function.Injective (b ∘ q.succAbove) := by
  obtain rfl | hpq := eq_or_ne p q
  · exact hp
  intro x y hxy
  have key (z : Fin (n + 1)) :
      (if z = p then q else z) ≠ p ∧ b (if z = p then q else z) = b z := by
    split_ifs with hzp
    · exact ⟨hpq.symm, hzp ▸ h.symm⟩
    · exact ⟨hzp, rfl⟩
  have hx := key (q.succAbove x)
  have hy := key (q.succAbove y)
  have := eq_of_injective_comp_succAbove hp hx.1 hy.1 (hx.2.trans (hxy.trans hy.2.symm))
  refine succAbove_right_injective (p := q) ?_
  split_ifs at this with h₁ h₂ h₂
  · exact h₁.trans h₂.symm
  · exact absurd this.symm (succAbove_ne q y)
  · exact absurd this (succAbove_ne q x)
  · exact this

/-- If `b p = b q` for `p ≠ q`, deleting the entry at `p` does not change the set of entries. -/
theorem range_comp_succAbove_of_eq {α : Type*} {n : ℕ} {b : Fin (n + 1) → α}
    {p q : Fin (n + 1)} (hpq : p ≠ q) (h : b p = b q) :
    Set.range (b ∘ p.succAbove) = Set.range b := by
  refine (Set.range_comp_subset_range _ _).antisymm ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = p
  · obtain ⟨z, hz⟩ := exists_succAbove_eq hpq.symm
    exact ⟨z, by simp [hz, hi, h]⟩
  · obtain ⟨z, hz⟩ := exists_succAbove_eq hi
    exact ⟨z, by simp [hz]⟩

/-- A tuple in `α ⊕ β` that starts in `α` and ends in `β` steps from `α` to `β` at some
position. -/
theorem exists_isLeft_castSucc_and_isRight_succ {α β : Type*} {n : ℕ}
    (x : Fin (n + 1) → α ⊕ β) (h0 : (x 0).isLeft) (hlast : (x (last n)).isRight) :
    ∃ l : Fin n, (x l.castSucc).isLeft ∧ (x l.succ).isRight := by
  by_contra! hne
  have hleft (k : Fin (n + 1)) : (x k).isLeft := by
    induction k using Fin.induction with
    | zero => exact h0
    | succ k ih => simpa using hne k ih
  exact absurd (hleft (last n)) (Sum.not_isLeft.mpr hlast)

/-- A tuple in `α ⊕ β` either steps from `β` back to `α` at some position, or never leaves `β`
once it has entered it. -/
theorem exists_isRight_castSucc_and_isLeft_succ_or_monotone {α β : Type*} {n : ℕ}
    (x : Fin (n + 1) → α ⊕ β) :
    (∃ l : Fin n, (x l.castSucc).isRight ∧ (x l.succ).isLeft) ∨
      Monotone fun k => (x k).isRight := by
  refine or_iff_not_imp_left.mpr fun h => monotone_iff_le_succ.mpr fun l => ?_
  push Not at h
  have hl := h l
  revert hl
  cases (x l.castSucc).isRight <;> cases hs : (x l.succ).isRight <;>
    simp [← Sum.not_isRight, hs]

/-- A tuple in `α ⊕ β` that starts in `α`, ends in `β` and never steps from `β` back to `α` steps
from `α` to `β` at exactly one position. -/
theorem existsUnique_isLeft_castSucc_and_isRight_succ {α β : Type*} {n : ℕ}
    (x : Fin (n + 1) → α ⊕ β) (h0 : (x 0).isLeft) (hlast : (x (last n)).isRight)
    (hstep : ∀ l : Fin n, (x l.castSucc).isRight → (x l.succ).isRight) :
    ∃! l : Fin n, (x l.castSucc).isLeft ∧ (x l.succ).isRight := by
  -- The level `0` on `α` and `1` on `β` is monotone along the tuple.
  set v : Fin (n + 1) → ℕ := fun k => if (x k).isLeft then 0 else 1 with hv
  have hmono : Monotone v := monotone_iff_le_succ.mpr fun l => by
    by_cases h : (x l.castSucc).isLeft
    · simp [hv, h]
    · have := hstep l (by simpa using h)
      simp [hv, h, Sum.not_isLeft.mpr this]
  have hcross (l : Fin n) : (x l.castSucc).isLeft → (x l.succ).isRight →
      v l.castSucc = 0 ∧ v l.succ = 1 := fun h₁ h₂ => by
    simp [hv, h₁, Sum.not_isLeft.mpr h₂]
  obtain ⟨l₀, h₁, h₂⟩ := exists_isLeft_castSucc_and_isRight_succ x h0 hlast
  refine ⟨l₀, ⟨h₁, h₂⟩, fun l ⟨hl₁, hl₂⟩ => ?_⟩
  obtain ⟨hv₁, hv₂⟩ := hcross l hl₁ hl₂
  obtain ⟨hv₀₁, hv₀₂⟩ := hcross l₀ h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hmono (castSucc_lt_iff_succ_le.mp (castSucc_lt_castSucc_iff.mpr h))
    omega
  · have := hmono (castSucc_lt_iff_succ_le.mp (castSucc_lt_castSucc_iff.mpr h))
    omega

/-- Inserting `f i.castSucc` at position `i.succ.succ` into a tuple `f : Fin (n + 2) → α` and then
deleting position `i.castSucc.castSucc` swaps the entries at `i.castSucc` and `i.succ`. -/
theorem insertNth_comp_succAbove_eq_comp_swap {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 2) → α) :
    i.succ.succ.insertNth (α := fun _ ↦ α) (f i.castSucc) f ∘ i.castSucc.castSucc.succAbove =
      f ∘ Equiv.swap i.castSucc i.succ := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = i.succ
  · subst hj
    have h : i.castSucc.castSucc.succAbove i.succ = i.succ.succ :=
      Fin.ext (by simp [val_succAbove])
    rw [h, insertNth_apply_same, Equiv.swap_apply_right]
  · have h : i.castSucc.castSucc.succAbove j =
        i.succ.succ.succAbove (Equiv.swap i.castSucc i.succ j) := by
      refine Fin.ext ?_
      by_cases hj' : j = i.castSucc
      · subst hj'
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hj' hj]
        simp only [val_succAbove, Fin.ext_iff, val_castSucc, val_succ] at hj hj' ⊢
        split_ifs <;> omega
    rw [h, insertNth_apply_succAbove]

/-- Finite dependent choice along `Fin N`: if for every tuple `p` of length less than `N` some `a`
satisfies `Q (range p) a`, then there is a tuple `p : Fin N → α` each of whose entries `p j`
satisfies `Q` relative to the set of the earlier entries. -/
theorem exists_tuple_forall_image_Iio {α : Type*} {Q : Set α → α → Prop} {N : ℕ}
    (h : ∀ m < N, ∀ p : Fin m → α, ∃ a, Q (Set.range p) a) :
    ∃ p : Fin N → α, ∀ j, Q (p '' Set.Iio j) (p j) := by
  induction N with
  | zero => exact ⟨finZeroElim, finZeroElim⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih fun m hm ↦ h m (hm.trans N.lt_succ_self)
    obtain ⟨a, ha⟩ := h N N.lt_succ_self p
    refine ⟨snoc p a, lastCases ?_ fun i ↦ ?_⟩
    · have hIio : Set.Iio (last N) = Set.range castSucc := by
        ext i
        simp [lt_def]
      rwa [hIio, ← Set.range_comp, snoc_comp_castSucc, snoc_last]
    · rw [← image_castSucc_Iio, ← Set.image_comp, snoc_comp_castSucc, snoc_castSucc]
      exact hp i

/-- Dropping the first `s` entries of a tuple intertwines with `List.drop` via `List.ofFn`. -/
theorem ofFn_drop_eq_drop_ofFn {α : Type*} {n : ℕ} (s : ℕ) (a : Fin n → α) :
    List.ofFn (fun l : Fin (n - s) ↦ a ⟨s + l, by have := l.isLt; omega⟩) = (List.ofFn a).drop s :=
  List.ext_getElem (by simp) fun m _ _ ↦ by simp

end Fin

namespace Nat

/-- Insert an entry at a natural position in a sequence, shifting later entries one place. -/
def insertNat {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) (k : ℕ) : X :=
  if k < p then f k else if k = p then x else f (k - 1)

/-- The defining formula for insertion into a sequence indexed by natural numbers. -/
theorem insertNat_def {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) (k : ℕ) :
    insertNat p x f k = (if k < p then f k else if k = p then x else f (k - 1)) := by
  unfold insertNat
  rfl

/-- At the insertion position, the sequence takes the inserted value. -/
@[simp]
theorem insertNat_apply_same {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) :
    insertNat p x f p = x := by
  simp [insertNat]

/-- Entries below the insertion position keep their original indices. -/
@[simp]
theorem insertNat_apply_below {X : Type*} {p k : ℕ} (h : k < p) (x : X) (f : ℕ → X) :
    insertNat p x f k = f k := by
  simp [insertNat, h]

/-- Entries above the insertion position come from the preceding original index. -/
@[simp]
theorem insertNat_apply_above {X : Type*} {p k : ℕ} (h : p < k) (x : X) (f : ℕ → X) :
    insertNat p x f k = f (k - 1) := by
  simp [insertNat, h.not_gt, h.ne']

end Nat

namespace Fin

/-- Restricting insertion on natural indices to a finite tuple agrees with tuple insertion. -/
theorem insertNth_comp_val_apply {X : Type*} {n : ℕ} (p k : Fin (n + 1)) (x : X)
    (f : ℕ → X) :
    p.insertNth (α := fun _ ↦ X) x (fun i ↦ f i.val) k = Nat.insertNat p.val x f k.val := by
  rcases lt_trichotomy k p with h | rfl | h
  · have hk : k.val < p.val := h
    rw [Fin.insertNth_apply_below h, Nat.insertNat_apply_below hk]
    simp
  · rw [Fin.insertNth_apply_same, Nat.insertNat_apply_same]
  · have hk : p.val < k.val := h
    rw [Fin.insertNth_apply_above h, Nat.insertNat_apply_above hk]
    simp

section InsertNth

variable {α : Type*} {n : ℕ}

/-- Inserting an entry after the first commutes with dropping the first entry. -/
theorem tail_insertNth_succ (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    tail (j.succ.insertNth (α := fun _ ↦ α) x a) = j.insertNth x (tail a) := by
  conv_lhs => rw [← cons_self_tail a, insertNth_succ_cons, tail_cons]

/-- Inserting an entry before the last commutes with dropping the last entry. -/
theorem init_insertNth_castSucc (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    init (j.castSucc.insertNth (α := fun _ ↦ α) x a) = j.insertNth x (init a) := by
  obtain ⟨g, rfl⟩ := val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  funext i
  exact (insertNth_comp_val_apply j.castSucc i.castSucc x g).trans
    (insertNth_comp_val_apply j i x g).symm

/-- Deleting entry `j` after inserting `a` at `j.succAbove i` is inserting `a` at `i` after deleting
entry `i.predAbove j`. -/
theorem removeNth_succAbove_insertNth (j : Fin (n + 2)) (i : Fin (n + 1)) (a : α)
    (x : Fin (n + 1) → α) :
    j.removeNth ((j.succAbove i).insertNth (α := fun _ ↦ α) a x) =
      i.insertNth a ((i.predAbove j).removeNth x) := by
  symm
  rw [insertNth_eq_iff]
  refine ⟨by simp [removeNth_apply], funext fun k ↦ ?_⟩
  simp only [removeNth_apply]
  rw [← succAbove_succAbove_succAbove_predAbove j i k, insertNth_apply_succAbove]

/-- For an associative operation, contracting adjacent entries at `i ≤ j` in either order gives the
same tuple. For `i = j` this is associativity, applied to the entries `i`, `i + 1` and `i + 2`. -/
theorem contractNth_contractNth {op : α → α → α} [Std.Associative op] {i j : Fin (n + 1)}
    (h : i ≤ j) (x : Fin (n + 3) → α) :
    contractNth j.castSucc op (contractNth i.castSucc.castSucc op x) =
      contractNth i.castSucc op (contractNth j.succ.castSucc op x) := by
  funext k
  rw [le_def] at h
  simp only [contractNth, val_castSucc, val_succ]
  split_ifs <;> first | omega | rfl | (rw [Std.Associative.assoc (op := op)]; rfl)

variable (op : α → α → α)

/-- Contracting the adjacent entries at `k` and `k + 1` of a tuple read off a sequence `g` indexed
by `ℕ` gives the tuple read off another sequence `G` indexed by `ℕ`. -/
private theorem exists_contractNth_castSucc_comp_val (k : Fin n) (g : ℕ → α) :
    ∃ G : ℕ → α, contractNth k.castSucc op (g ∘ val) = (fun t : Fin n ↦ G t) ∧
      G = fun t : ℕ ↦ if t < k then g t else if t = k then op (g t) (g (t + 1)) else g (t + 1) :=
  ⟨_, funext fun t ↦ by simp [contractNth], rfl⟩

/-- Inserting an entry after a contracted pair of adjacent entries commutes with the
contraction. -/
theorem contractNth_castSucc_castSucc_insertNth_succ {j : Fin (n + 1)} {k : Fin n}
    (hkj : k.castSucc < j) (x : α) (a : Fin (n + 1) → α) :
    contractNth k.castSucc.castSucc op (j.succ.insertNth (α := fun _ ↦ α) x a) =
      j.insertNth x (contractNth k.castSucc op a) := by
  obtain ⟨g, rfl⟩ := val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  -- Write both tuples as restrictions of sequences indexed by `ℕ`, and compare entries by
  -- the arithmetic of their indices.
  obtain ⟨G, hc, hG⟩ := exists_contractNth_castSucc_comp_val op k g
  funext i
  rw [hc, insertNth_comp_val_apply]
  simp only [Function.comp_def, contractNth, insertNth_comp_val_apply, val_castSucc, val_succ,
    Nat.insertNat_def, hG]
  rw [lt_def, val_castSucc] at hkj
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- Inserting an entry before a contracted pair of adjacent entries commutes with the
contraction. -/
theorem contractNth_succ_castSucc_insertNth_castSucc {j : Fin (n + 1)} {k : Fin n}
    (hjk : j ≤ k.castSucc) (x : α) (a : Fin (n + 1) → α) :
    contractNth k.succ.castSucc op (j.castSucc.insertNth (α := fun _ ↦ α) x a) =
      j.insertNth x (contractNth k.castSucc op a) := by
  obtain ⟨g, rfl⟩ := val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  -- As in `contractNth_castSucc_castSucc_insertNth_succ`, compare entries through `ℕ`.
  obtain ⟨G, hc, hG⟩ := exists_contractNth_castSucc_comp_val op k g
  funext i
  rw [hc, insertNth_comp_val_apply]
  simp only [Function.comp_def, contractNth, insertNth_comp_val_apply, val_castSucc, val_succ,
    Nat.insertNat_def, hG]
  rw [le_def, val_castSucc] at hjk
  split_ifs <;> first | omega | rfl | (congr 1; omega) | (congr 2; omega)

end InsertNth

/-- The range of a pair `u : Fin 2 → α` is `{u 0, u 1}`. -/
theorem range_fin_two {α : Type*} (u : Fin 2 → α) : Set.range u = {u 0, u 1} := by
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- The range of a triple consists of its three entries. -/
theorem range_fin_three {α : Type*} (u : Fin 3 → α) : Set.range u = {u 0, u 1, u 2} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- A tuple given by the reverse recurrence `u i.castSucc = f i (u i.succ)` exists and is unique
once its last entry is fixed. -/
theorem existsUnique_last_eq_and_forall_castSucc_eq {m : ℕ} {α : Fin (m + 1) → Sort*}
    (x : α (last m)) (f : ∀ i : Fin m, α i.succ → α i.castSucc) :
    ∃! u : ∀ i, α i, u (last m) = x ∧ ∀ i : Fin m, u i.castSucc = f i (u i.succ) := by
  refine ⟨fun j ↦ reverseInduction (motive := α) x f j,
    ⟨reverseInduction_last .., fun i ↦ reverseInduction_castSucc ..⟩, fun u ⟨hu, hu'⟩ ↦ ?_⟩
  funext j
  induction j using reverseInduction with
  | last => rw [hu, reverseInduction_last]
  | cast i ih => rw [hu', ih, reverseInduction_castSucc]

end Fin
