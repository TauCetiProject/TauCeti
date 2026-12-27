/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.List.CommonPrefix
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The action of a free group on infinite reduced words

An infinite reduced word in the generators of a free group is a sequence of letters in which no
letter is followed by its inverse. These words correspond to the ends of the Cayley tree of the free
group; this is not formalized here. The free group acts on them by multiplication on the left:
multiplying by a letter `x` deletes the first letter if that is `x⁻¹`, and puts `x` in front
otherwise.

As in Mathlib's `FreeGroup`, a letter is a pair `(a, b) : α × Bool`, standing for the generator `a`
if `b` is true and for its inverse if `b` is false. So the inverse of the letter `x` is
`(x.1, !x.2)`.

## Main declarations

* `TauCeti.FreeGroup.InfiniteReducedWord`: infinite reduced words, with the action of the free
  group.
* `TauCeti.FreeGroup.InfiniteReducedWord.initial`: the element of the free group spelled by the
  first `n` letters. Its inverse deletes these letters
  (`TauCeti.FreeGroup.InfiniteReducedWord.inv_initial_smul`).
* `TauCeti.FreeGroup.InfiniteReducedWord.exists_forall_mul_initial_eq`: up to a shift of the
  lengths, multiplication by `g` turns the initial parts of `ξ` into those of `g • ξ`.
* `TauCeti.FreeGroup.InfiniteReducedWord.mk_smul_apply_of_ne`: in the product of a finite reduced
  word `w` and an infinite one, the letters of `w` that precede the place where the cancellation
  stops survive.
-/

public section

open Function FreeGroup

namespace TauCeti.FreeGroup

variable {α : Type*}

/-- An infinite reduced word: a sequence of letters in which no letter is followed by its inverse.
The condition is the one in Mathlib's `FreeGroup.IsReduced`. -/
structure InfiniteReducedWord (α : Type*) where
  /-- The word with a given sequence of letters. -/
  ofSeq ::
  /-- The letters of the word. -/
  letter : ℕ → α × Bool
  /-- No letter is followed by its inverse. -/
  isReduced_letter (n : ℕ) : (letter n).1 = (letter (n + 1)).1 → (letter n).2 = (letter (n + 1)).2

namespace InfiniteReducedWord

instance : FunLike (InfiniteReducedWord α) ℕ (α × Bool) where
  coe := letter
  coe_injective ξ η h := by cases ξ; cases η; congr

/-- The letters of a word are the values of the word as a function. -/
@[simp]
theorem letter_eq_coe (ξ : InfiniteReducedWord α) : ξ.letter = ξ := (rfl)

/-- A word given by a sequence of letters has these letters. -/
@[simp]
theorem coe_ofSeq (f : ℕ → α × Bool) (hf) : ⇑(ofSeq f hf) = f := (rfl)

@[ext]
theorem ext {ξ η : InfiniteReducedWord α} (h : ∀ n, ξ n = η n) : ξ = η := DFunLike.ext ξ η h

/-- An infinite reduced word satisfies the condition of Mathlib's `FreeGroup.IsReduced`. -/
theorem snd_eq_of_fst_eq (ξ : InfiniteReducedWord α) (n : ℕ) :
    (ξ n).1 = (ξ (n + 1)).1 → (ξ n).2 = (ξ (n + 1)).2 :=
  ξ.isReduced_letter n

/-- No letter of an infinite reduced word is followed by its inverse. -/
theorem apply_succ_ne (ξ : InfiniteReducedWord α) (n : ℕ) : ξ (n + 1) ≠ ((ξ n).1, !(ξ n).2) :=
  ne_inv_letter_iff.2 (ξ.snd_eq_of_fst_eq n)

/-- The constant word `x x x ⋯`. -/
def const (x : α × Bool) : InfiniteReducedWord α := ⟨fun _ ↦ x, fun _ _ ↦ rfl⟩

@[simp]
theorem const_apply (x : α × Bool) (n : ℕ) : const x n = x := (rfl)

/-- Different letters give different constant words. -/
theorem const_injective : Injective (const : α × Bool → InfiniteReducedWord α) :=
  fun x y h ↦ by simpa using DFunLike.congr_fun h 0

/-- If there is at most one generator, every infinite reduced word is constant. -/
theorem const_bijective_of_subsingleton [Subsingleton α] :
    Bijective (const : α × Bool → InfiniteReducedWord α) := by
  refine ⟨const_injective, fun ξ ↦ ⟨ξ 0, ext fun n ↦ ?_⟩⟩
  rw [const_apply]
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (Prod.ext (Subsingleton.elim _ _)
      (ξ.snd_eq_of_fst_eq n (Subsingleton.elim _ _)))

/-- There are at least three infinite reduced words in at least two generators. -/
theorem three_le_card [Nontrivial α] : 3 ≤ ENat.card (InfiniteReducedWord α) := by
  have hα : 2 ≤ ENat.card α := by
    simpa [one_add_one_eq_two] using
      Order.add_one_le_of_lt ((ENat.one_lt_card_iff_nontrivial α).2 ‹_›)
  calc
    3 ≤ 2 * 2 := by decide
    _ ≤ ENat.card α * ENat.card Bool := by gcongr; simp
    _ = ENat.card (α × Bool) := (ENat.card_prod α Bool).symm
    _ ≤ ENat.card (InfiniteReducedWord α) := ENat.card_le_card_of_injective const_injective

/-- The infinite reduced word obtained by deleting the first `n` letters. -/
def drop (n : ℕ) (ξ : InfiniteReducedWord α) : InfiniteReducedWord α :=
  ⟨fun k ↦ ξ (k + n), fun k ↦ by simpa only [Nat.add_right_comm] using ξ.snd_eq_of_fst_eq (k + n)⟩

@[simp]
theorem drop_apply (n : ℕ) (ξ : InfiniteReducedWord α) (k : ℕ) : ξ.drop n k = ξ (k + n) := (rfl)

@[simp]
theorem drop_zero (ξ : InfiniteReducedWord α) : ξ.drop 0 = ξ := ext fun _ ↦ by simp

open Classical in
/-- Multiplication of an infinite reduced word by a letter on the left. -/
private noncomputable def letterMul (x : α × Bool) (ξ : InfiniteReducedWord α) :
    InfiniteReducedWord α :=
  if h : ξ 0 = (x.1, !x.2) then ξ.drop 1 else
    ⟨fun | 0 => x | n + 1 => ξ n, fun
      | 0 => ne_inv_letter_iff.1 h
      | n + 1 => ξ.snd_eq_of_fst_eq n⟩

private theorem letterMul_of_eq {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 = (x.1, !x.2)) : letterMul x ξ = ξ.drop 1 := dite_eq_left h

private theorem letterMul_apply_zero {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 ≠ (x.1, !x.2)) : letterMul x ξ 0 = x := by
  simp [letterMul, h]

private theorem letterMul_apply_succ {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 ≠ (x.1, !x.2)) (n : ℕ) : letterMul x ξ (n + 1) = ξ n := by
  simp [letterMul, h]

private theorem letterMul_letterMul {x y : α × Bool} (hxy : y = (x.1, !x.2))
    (ξ : InfiniteReducedWord α) : letterMul x (letterMul y ξ) = ξ := by
  have hx : x = (y.1, !y.2) := by simp [hxy]
  by_cases h : ξ 0 = x
  · have h1 : ξ 1 ≠ (x.1, !x.2) := h ▸ ξ.apply_succ_ne 0
    rw [letterMul_of_eq (h.trans hx)]
    ext1 n
    cases n with
    | zero => rw [letterMul_apply_zero (by simpa using h1), h]
    | succ n => rw [letterMul_apply_succ (by simpa using h1), drop_apply]
  · rw [hx] at h
    rw [letterMul_of_eq (by rw [letterMul_apply_zero h, hxy])]
    ext1 n
    rw [drop_apply, letterMul_apply_succ h]

/-- Multiplication of infinite reduced words on the left, as a homomorphism to permutations. -/
private noncomputable def _root_.FreeGroup.toPermInfiniteReducedWord :
    FreeGroup α →* Equiv.Perm (InfiniteReducedWord α) :=
  FreeGroup.lift fun a ↦ ⟨letterMul (a, true), letterMul (a, false), letterMul_letterMul rfl,
    letterMul_letterMul rfl⟩

/-- The free group acts on infinite reduced words by multiplication on the left. -/
@[no_expose]
noncomputable instance : MulAction (FreeGroup α) (InfiniteReducedWord α) :=
  MulAction.compHom _ toPermInfiniteReducedWord

private theorem mk_singleton_smul (x : α × Bool) (ξ : InfiniteReducedWord α) :
    mk [x] • ξ = letterMul x ξ := by
  -- `MulAction.compHom` lets `g` act as `toPermInfiniteReducedWord g`.
  change toPermInfiniteReducedWord (mk [x]) ξ = _
  obtain ⟨a, _ | _⟩ := x <;> simp [toPermInfiniteReducedWord, Equiv.Perm.inv_def]

/-- A letter cancels against its inverse at the start of an infinite reduced word. -/
theorem mk_singleton_smul_eq_drop {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 = (x.1, !x.2)) : mk [x] • ξ = ξ.drop 1 := by
  rw [mk_singleton_smul, letterMul_of_eq h]

/-- If the letter `x` does not cancel against the infinite reduced word `ξ`, then `x • ξ` starts
with `x`. -/
theorem mk_singleton_smul_apply_zero {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 ≠ (x.1, !x.2)) : (mk [x] • ξ) 0 = x := by
  rw [mk_singleton_smul, letterMul_apply_zero h]

/-- If the letter `x` does not cancel against the infinite reduced word `ξ`, then `x • ξ` continues
with `ξ` after its first letter. -/
theorem mk_singleton_smul_apply_succ {x : α × Bool} {ξ : InfiniteReducedWord α}
    (h : ξ 0 ≠ (x.1, !x.2)) (n : ℕ) : (mk [x] • ξ) (n + 1) = ξ n := by
  rw [mk_singleton_smul, letterMul_apply_succ h]

/-- The generator `a` cancels against its inverse at the start of an infinite reduced word. -/
theorem of_smul_eq_drop {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 = (a, false)) :
    of a • ξ = ξ.drop 1 := by
  rw [← mk_eq_of, mk_singleton_smul_eq_drop h]

/-- If the infinite reduced word `ξ` does not start with the inverse of the generator `a`, then
`of a • ξ` starts with `a`. -/
theorem of_smul_apply_zero {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 ≠ (a, false)) :
    (of a • ξ) 0 = (a, true) := by
  rw [← mk_eq_of, mk_singleton_smul_apply_zero h]

/-- If the infinite reduced word `ξ` does not start with the inverse of the generator `a`, then
`of a • ξ` continues with `ξ` after its first letter. -/
theorem of_smul_apply_succ {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 ≠ (a, false))
    (n : ℕ) : (of a • ξ) (n + 1) = ξ n := by
  rw [← mk_eq_of, mk_singleton_smul_apply_succ h]

/-- The inverse of the generator `a` cancels against `a` at the start of an infinite reduced
word. -/
theorem inv_of_smul_eq_drop {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 = (a, true)) :
    (of a)⁻¹ • ξ = ξ.drop 1 := by
  rw [← mk_eq_inv_of, mk_singleton_smul_eq_drop h]

/-- If the infinite reduced word `ξ` does not start with the generator `a`, then `(of a)⁻¹ • ξ`
starts with the inverse of `a`. -/
theorem inv_of_smul_apply_zero {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 ≠ (a, true)) :
    ((of a)⁻¹ • ξ) 0 = (a, false) := by
  rw [← mk_eq_inv_of, mk_singleton_smul_apply_zero h]

/-- If the infinite reduced word `ξ` does not start with the generator `a`, then `(of a)⁻¹ • ξ`
continues with `ξ` after its first letter. -/
theorem inv_of_smul_apply_succ {a : α} {ξ : InfiniteReducedWord α} (h : ξ 0 ≠ (a, true))
    (n : ℕ) : ((of a)⁻¹ • ξ) (n + 1) = ξ n := by
  rw [← mk_eq_inv_of, mk_singleton_smul_apply_succ h]

/-- The element of the free group spelled by the first `n` letters of an infinite reduced word. -/
def initial (ξ : InfiniteReducedWord α) (n : ℕ) : FreeGroup α := mk ((List.range n).map ξ)

/-- The defining formula of `TauCeti.FreeGroup.InfiniteReducedWord.initial`. -/
theorem initial_def (ξ : InfiniteReducedWord α) (n : ℕ) :
    ξ.initial n = mk ((List.range n).map ξ) := (rfl)

@[simp]
theorem initial_zero (ξ : InfiniteReducedWord α) : ξ.initial 0 = 1 := by
  simp [initial_def, one_eq_mk]

/-- The element spelled by one more letter. -/
theorem initial_succ (ξ : InfiniteReducedWord α) (n : ℕ) :
    ξ.initial (n + 1) = ξ.initial n * mk [ξ n] := by
  simp [initial_def, List.range_succ]

/-- The first `n` letters of an infinite reduced word form a finite reduced word. -/
theorem isReduced_map_range (ξ : InfiniteReducedWord α) (n : ℕ) :
    IsReduced ((List.range n).map ξ) := by
  refine List.isChain_iff_getElem.2 fun i hi ↦ ?_
  simpa using ξ.snd_eq_of_fst_eq i

/-- The reduced word of the element spelled by the first `n` letters consists of these letters. -/
@[simp]
theorem toWord_initial [DecidableEq α] (ξ : InfiniteReducedWord α) (n : ℕ) :
    (ξ.initial n).toWord = (List.range n).map ξ := by
  rw [initial_def, toWord_mk, (ξ.isReduced_map_range n).reduce_eq]

/-- The element spelled by the first `n` letters has length `n`. -/
@[simp]
theorem norm_initial [DecidableEq α] (ξ : InfiniteReducedWord α) (n : ℕ) :
    (ξ.initial n).norm = n := by
  simp [norm]

/-- The common prefix of the first `n` letters of `ξ` with a list `l` has at least `k` letters if
and only if `k ≤ n` and the first `k` entries of `l` are those of `ξ`. -/
theorem le_commonPrefixLength_map_range_iff [DecidableEq α] (ξ : InfiniteReducedWord α) {k n : ℕ}
    {l : List (α × Bool)} : k ≤ List.commonPrefixLength ((List.range n).map ξ) l ↔
      k ≤ n ∧ ∀ i < k, l[i]? = some (ξ i) := by
  have hpre : (List.range k).map ξ <+: l ↔ ∀ i < k, l[i]? = some (ξ i) := by
    simp [List.prefix_iff_getElem?]
  rw [List.le_commonPrefixLength_iff, List.length_map, List.length_range, ← hpre]
  refine and_congr_right fun hk ↦ ?_
  rw [← List.map_take, List.take_range, min_eq_left hk]
  exact ⟨fun h ↦ h.2 ▸ List.take_prefix k l,
    fun h ↦ ⟨by simpa using h.length_le, by simpa using List.prefix_iff_eq_take.1 h⟩⟩

/-- An infinite reduced word is the product of its first `n` letters and the remaining word. -/
@[simp]
theorem initial_smul_drop (ξ : InfiniteReducedWord α) (n : ℕ) : ξ.initial n • ξ.drop n = ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ξ.drop (n + 1) 0 ≠ ((ξ n).1, !(ξ n).2) := by simpa using ξ.apply_succ_ne n
    have : mk [ξ n] • ξ.drop (n + 1) = ξ.drop n := by
      ext1 k
      cases k with
      | zero => rw [mk_singleton_smul_apply_zero h, drop_apply, zero_add]
      | succ k =>
        rw [mk_singleton_smul_apply_succ h, drop_apply, drop_apply, Nat.succ_add_eq_add_succ]
    rw [initial_succ, mul_smul, this, ih]

/-- The inverse of the element spelled by the first `n` letters deletes these letters. -/
@[simp]
theorem inv_initial_smul (ξ : InfiniteReducedWord α) (n : ℕ) :
    (ξ.initial n)⁻¹ • ξ = ξ.drop n := by
  rw [inv_smul_eq_iff, initial_smul_drop]

/-- Multiplication by `g` turns the initial parts of `ξ`, from some place on, into the initial parts
of `g • ξ`, with a fixed shift of the lengths. -/
theorem exists_forall_mul_initial_eq (g : FreeGroup α) (ξ : InfiniteReducedWord α) :
    ∃ a b, ∀ n, g * ξ.initial (n + a) = (g • ξ).initial (n + b) := by
  have key (x : α × Bool) (ξ : InfiniteReducedWord α) :
      ∃ a b, ∀ n, mk [x] * ξ.initial (n + a) = (mk [x] • ξ).initial (n + b) := by
    by_cases h : ξ 0 = (x.1, !x.2)
    · refine ⟨1, 0, fun n ↦ ?_⟩
      induction n with
      | zero =>
        rw [zero_add, initial_succ, initial_zero, one_mul, h, ← inv_mk_singleton, mul_inv_cancel,
          initial_zero]
      | succ n ih =>
        rw [initial_succ, ← mul_assoc, ih, add_zero, add_zero, initial_succ,
          mk_singleton_smul_eq_drop h, drop_apply]
    · refine ⟨0, 1, fun n ↦ ?_⟩
      induction n with
      | zero => simp [initial_succ, mk_singleton_smul_apply_zero h]
      | succ n ih =>
        rw [add_zero] at ih
        rw [add_zero, initial_succ, ← mul_assoc, ih, initial_succ _ (n + 1),
          mk_singleton_smul_apply_succ h]
  induction g using FreeGroup.induction_on generalizing ξ with
  | one => exact ⟨0, 0, by simp⟩
  | of a => simpa only [mk_eq_of] using key (a, true) ξ
  | inv_of a _ => simpa only [mk_eq_inv_of] using key (a, false) ξ
  | mul g h hg hh =>
    obtain ⟨a, b, hab⟩ := hh ξ
    obtain ⟨c, d, hcd⟩ := hg (h • ξ)
    refine ⟨c + a, b + d, fun n ↦ ?_⟩
    rw [mul_assoc, ← add_assoc, hab, Nat.add_right_comm, hcd, mul_smul, add_assoc]

/-- If an infinite reduced word `η` starts with the inverse of `w`, all of `w` cancels in the
product of `w` and `η`. -/
theorem mk_smul_eq_drop {w : List (α × Bool)} {η : InfiniteReducedWord α}
    (h : (List.range w.length).map η = invRev w) : mk w • η = η.drop w.length := by
  rw [← inv_initial_smul, initial_def, h, ← inv_mk, inv_inv]

/-- Let `w` be a finite reduced word and `η` an infinite one. If the letter of `η` that meets the
letter `w[j]` is not its inverse, then the first `j + 1` letters of `w` survive in the product of
`w` and `η`. -/
theorem mk_smul_apply_of_ne {w : List (α × Bool)} (hw : IsReduced w) {η : InfiniteReducedWord α}
    {j : ℕ} (hj : j < w.length) (hη : η (w.length - 1 - j) ≠ (w[j].1, !w[j].2)) {i : ℕ}
    (hi : i ≤ j) : (mk w • η) i = w[i] := by
  induction w generalizing i j with
  | nil => simp at hj
  | cons x w ih =>
    have hw' : IsReduced w := hw.tail
    have hcons : mk (x :: w) • η = mk [x] • mk w • η := by
      rw [← mul_smul, mul_mk, List.singleton_append]
    -- The letter `x` does not cancel against the product of the remaining word with `η`.
    have hx : (mk w • η) 0 ≠ (x.1, !x.2) := by
      by_cases hc : ∀ (k : ℕ) (hk : k < w.length), η (w.length - 1 - k) = (w[k].1, !w[k].2)
      · -- If all of `w` cancels, then `j = 0` and `x` meets the letter of `η` in the hypothesis.
        rw [mk_smul_eq_drop (map_range_eq_invRev_iff.2 hc), drop_apply, zero_add]
        rcases j with _ | j
        · simpa using hη
        · refine absurd ?_ hη
          simpa [Nat.sub_sub, Nat.add_comm 1] using hc j (by simpa using hj)
      · -- Otherwise the first letter of `w` survives.
        obtain ⟨k, hk, hηk⟩ := by simpa only [not_forall] using hc
        rw [ih hw' hk hηk (Nat.zero_le k)]
        have h := List.isChain_iff_getElem.1 hw 0 (by simpa using Nat.zero_lt_of_lt hk)
        exact ne_inv_letter_iff.2 (by simpa using h)
    rw [hcons]
    cases i with
    | zero => simpa using mk_singleton_smul_apply_zero hx
    | succ i =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
      rw [mk_singleton_smul_apply_succ hx, List.getElem_cons_succ]
      refine ih hw' (by simpa using hj) ?_ (Nat.le_of_succ_le_succ hi)
      simpa [Nat.sub_sub, Nat.add_comm 1] using hη

/-- If `η` and `ξ` differ in the place `k`, then for `i + k < n` the `i`-th letter of the product of
`(ξ.initial n)⁻¹` and `η` is the inverse of `ξ (n - 1 - i)`. So for `k < n` the product starts with
the inverses of the letters `ξ (n - 1), …, ξ k`. -/
theorem inv_initial_smul_apply_of_ne {ξ η : InfiniteReducedWord α} {k n i : ℕ} (hk : η k ≠ ξ k)
    (hi : i + k < n) :
    ((ξ.initial n)⁻¹ • η) i = ((ξ (n - 1 - i)).1, !(ξ (n - 1 - i)).2) := by
  have hred : IsReduced (invRev ((List.range n).map ξ)) := (ξ.isReduced_map_range n).invRev
  rw [initial_def, inv_mk, mk_smul_apply_of_ne hred (j := n - 1 - k) (by simp; lia) ?_ (by lia)]
  · simp
  · simpa [show n - 1 - (n - 1 - k) = k by lia] using hk

end InfiniteReducedWord

end TauCeti.FreeGroup
