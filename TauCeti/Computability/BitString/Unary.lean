/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Infix
import TauCeti.Data.List.Infix

/-!
# Unary block encoding of lists of natural numbers

Each natural number `a : ℕ` is encoded as the unary block `unaryBlock a = 1^a 0`
(`List.replicate a true ++ [false]`), and a finite sequence `σ : List ℕ` is encoded as the
concatenation `unaryEncode σ = σ.flatMap unaryBlock`. Because each block is terminated by `false`,
the encoding is prefix-reflecting and injective, and the left-to-right scanner `decodeUnary`
recovers the completed natural-number entries together with the trailing run of `true` bits.

## Main definitions

* `TauCeti.BitString.unaryBlock`: unary encoding `1^a 0` of a single natural number.
* `TauCeti.BitString.unaryEncode`: concatenation of unary blocks for a `List ℕ`.
* `TauCeti.BitString.decodeUnaryStep`: single-bit transition function for the unary decoder.
* `TauCeti.BitString.decodeUnary`: left-to-right scanner returning completed entries and trailing
  `true` count.

## Main results

* `TauCeti.BitString.unaryBlock_append_eq_iff`, `TauCeti.BitString.unaryBlock_injective`,
  `TauCeti.BitString.unaryBlock_inj`: unique parsing and injectivity of single unary blocks.
* `TauCeti.BitString.unaryEncode_prefix_iff`, `TauCeti.BitString.unaryEncode_injective`,
  `TauCeti.BitString.unaryEncode_inj`: prefix reflection and injectivity of `unaryEncode`.
* `TauCeti.BitString.exists_eq_append_cons_of_unaryEncode_replicate_isPrefix`: a prefix extending
  `unaryEncode σ` by `k + 1` copies of `true` forces a next entry at least `k + 1`.
* `TauCeti.BitString.eq_unaryEncode_decodeUnary`,
  `TauCeti.BitString.decodeUnary_unaryEncode_append_replicate`,
  `TauCeti.BitString.decodeUnary_unaryEncode`: round-trip laws for `decodeUnary`.
* `TauCeti.BitString.decodeUnary_fst_prefix_append`,
  `TauCeti.BitString.decodeUnary_fst_prefix_of_prefix`: prefix monotonicity of the decoded list.
-/

public section

namespace TauCeti.BitString

/-- Encode a natural number `a` in unary as `a` copies of `true` followed by `false`. -/
def unaryBlock (a : ℕ) : List Bool :=
  List.replicate a true ++ [false]

/-- Unfolding lemma for `unaryBlock`. -/
theorem unaryBlock_def (a : ℕ) : unaryBlock a = List.replicate a true ++ [false] :=
  (rfl)

@[simp]
theorem unaryBlock_zero : unaryBlock 0 = [false] :=
  (rfl)

@[simp]
theorem unaryBlock_succ (a : ℕ) : unaryBlock (a + 1) = true :: unaryBlock a := by
  simp [unaryBlock, List.replicate_succ]

@[simp]
theorem length_unaryBlock (a : ℕ) : (unaryBlock a).length = a + 1 := by
  simp [unaryBlock]

/-- Single unary blocks admit unique parsing before arbitrary suffixes. -/
@[simp↓]
theorem unaryBlock_append_eq_iff {a b : ℕ} {u v : List Bool} :
    unaryBlock a ++ u = unaryBlock b ++ v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    simp only [unaryBlock, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, hrest⟩ :=
      (List.replicate_append_eq_replicate_append_iff (by simp) (by simp)).1 h
    exact ⟨rfl, (List.cons.inj hrest).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `unaryBlock` is injective. -/
theorem unaryBlock_injective : Function.Injective unaryBlock := fun a b h =>
  (unaryBlock_append_eq_iff (u := []) (v := []).1 (by simp only [List.append_nil, h])).1

/-- Two unary blocks are equal if and only if they encode the same natural number. -/
@[simp↓]
theorem unaryBlock_inj {a b : ℕ} : unaryBlock a = unaryBlock b ↔ a = b :=
  unaryBlock_injective.eq_iff

/-- Encode a list of natural numbers by concatenating the unary blocks of its entries. -/
def unaryEncode (σ : List ℕ) : List Bool :=
  σ.flatMap unaryBlock

/-- Unfolding lemma for `unaryEncode`. -/
theorem unaryEncode_def (σ : List ℕ) : unaryEncode σ = σ.flatMap unaryBlock :=
  (rfl)

@[simp]
theorem unaryEncode_nil : unaryEncode [] = [] :=
  (rfl)

theorem unaryEncode_cons (a : ℕ) (σ : List ℕ) :
    unaryEncode (a :: σ) = unaryBlock a ++ unaryEncode σ :=
  (rfl)

theorem unaryEncode_append (σ τ : List ℕ) :
    unaryEncode (σ ++ τ) = unaryEncode σ ++ unaryEncode τ := by
  simp [unaryEncode, List.flatMap_append]

/-- Single-bit transition function for `decodeUnary`: `true` increments the trailing-ones counter,
and `false` finishes the current natural-number block. -/
def decodeUnaryStep (p : List ℕ × ℕ) (b : Bool) : List ℕ × ℕ :=
  if b then (p.1, p.2 + 1) else (p.1 ++ [p.2], 0)

@[simp]
theorem decodeUnaryStep_true (p : List ℕ × ℕ) : decodeUnaryStep p true = (p.1, p.2 + 1) :=
  (rfl)

@[simp]
theorem decodeUnaryStep_false (p : List ℕ × ℕ) : decodeUnaryStep p false = (p.1 ++ [p.2], 0) :=
  (rfl)

/-- Left-to-right scanner returning the list of completed unary blocks together with the count of
trailing `true` bits. -/
def decodeUnary (bs : List Bool) : List ℕ × ℕ :=
  bs.foldl decodeUnaryStep ([], 0)

/-- Unfolding lemma for `decodeUnary`. -/
theorem decodeUnary_def (bs : List Bool) : decodeUnary bs = bs.foldl decodeUnaryStep ([], 0) :=
  (rfl)

@[simp]
theorem decodeUnary_nil : decodeUnary [] = ([], 0) :=
  (rfl)

@[simp]
theorem decodeUnary_append_singleton (bs : List Bool) (b : Bool) :
    decodeUnary (bs ++ [b]) = decodeUnaryStep (decodeUnary bs) b := by
  simp [decodeUnary]

private theorem foldl_decodeUnaryStep_replicate_true (acc : List ℕ) (m k : ℕ) :
    (List.replicate k true).foldl decodeUnaryStep (acc, m) = (acc, m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, decodeUnaryStep_true, ih]
    congr 1
    omega

private theorem foldl_decodeUnaryStep_unaryBlock (acc : List ℕ) (a : ℕ) :
    (unaryBlock a).foldl decodeUnaryStep (acc, 0) = (acc ++ [a], 0) := by
  rw [unaryBlock_def, List.foldl_append, foldl_decodeUnaryStep_replicate_true,
    List.foldl_cons, List.foldl_nil, decodeUnaryStep_false, Nat.zero_add]

private theorem foldl_decodeUnaryStep_unaryEncode (acc σ : List ℕ) :
    (unaryEncode σ).foldl decodeUnaryStep (acc, 0) = (acc ++ σ, 0) := by
  induction σ generalizing acc with
  | nil => simp
  | cons a σ ih =>
    rw [unaryEncode_cons, List.foldl_append, foldl_decodeUnaryStep_unaryBlock, ih,
      List.append_assoc, List.singleton_append]

/-- Every binary string decomposes as the unary encoding of its completed entries followed by the
remaining trailing `true` bits. -/
theorem eq_unaryEncode_decodeUnary (bs : List Bool) :
    bs = unaryEncode (decodeUnary bs).1 ++ List.replicate (decodeUnary bs).2 true := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [decodeUnary_append_singleton]
    cases b with
    | true =>
      rw [decodeUnaryStep_true]
      conv_lhs => rw [ih]
      simp [List.replicate_succ', List.append_assoc]
    | false =>
      rw [decodeUnaryStep_false]
      conv_lhs => rw [ih]
      simp [unaryEncode_append, unaryEncode_cons, unaryBlock, List.append_assoc]

/-- Scanning `unaryEncode σ` followed by `k` copies of `true` recovers `(σ, k)`. -/
@[simp↓]
theorem decodeUnary_unaryEncode_append_replicate (σ : List ℕ) (k : ℕ) :
    decodeUnary (unaryEncode σ ++ List.replicate k true) = (σ, k) := by
  rw [decodeUnary_def, List.foldl_append, foldl_decodeUnaryStep_unaryEncode, List.nil_append,
    foldl_decodeUnaryStep_replicate_true, Nat.zero_add]

/-- Scanning `unaryEncode σ` recovers `(σ, 0)`. -/
@[simp↓]
theorem decodeUnary_unaryEncode (σ : List ℕ) : decodeUnary (unaryEncode σ) = (σ, 0) := by
  simpa only [List.replicate_zero, List.append_nil] using
    decodeUnary_unaryEncode_append_replicate σ 0

/-- Appending bits to a string only extends the list of completed entries returned by
`decodeUnary`. -/
theorem decodeUnary_fst_prefix_append (bs cs : List Bool) :
    (decodeUnary bs).1 <+: (decodeUnary (bs ++ cs)).1 := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs b ih =>
    rw [← List.append_assoc]
    refine ih.trans ?_
    rw [decodeUnary_append_singleton]
    cases b <;> simp

/-- `decodeUnary`'s completed-entry list is monotone with respect to `List.IsPrefix`. -/
theorem decodeUnary_fst_prefix_of_prefix {bs cs : List Bool} (h : bs <+: cs) :
    (decodeUnary bs).1 <+: (decodeUnary cs).1 := by
  obtain ⟨t, rfl⟩ := h
  exact decodeUnary_fst_prefix_append bs t

/-- `unaryEncode` both preserves and reflects the list prefix relation. -/
@[simp↓]
theorem unaryEncode_prefix_iff {σ τ : List ℕ} :
    unaryEncode σ <+: unaryEncode τ ↔ σ <+: τ :=
  ⟨fun h => by simpa using decodeUnary_fst_prefix_of_prefix h,
   fun h => h.flatMap unaryBlock⟩

/-- `unaryEncode` is injective. -/
theorem unaryEncode_injective : Function.Injective unaryEncode := fun σ τ h => by
  have h₁ : σ <+: τ := unaryEncode_prefix_iff.1 (by rw [h])
  have h₂ : τ <+: σ := unaryEncode_prefix_iff.1 (by rw [h])
  exact h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

@[simp↓]
theorem unaryEncode_inj {σ τ : List ℕ} : unaryEncode σ = unaryEncode τ ↔ σ = τ :=
  unaryEncode_injective.eq_iff

/-- If `unaryEncode σ` followed by `k + 1` copies of `true` is a prefix of `unaryEncode τ`, then
`τ` extends `σ` with a next entry of at least `k + 1`. -/
theorem exists_eq_append_cons_of_unaryEncode_replicate_isPrefix {σ τ : List ℕ} {k : ℕ}
    (h : unaryEncode σ ++ List.replicate (k + 1) true <+: unaryEncode τ) :
    ∃ a τ', τ = σ ++ a :: τ' ∧ k + 1 ≤ a := by
  obtain ⟨ρ, rfl⟩ := unaryEncode_prefix_iff.1 ((List.prefix_append _ _).trans h)
  rw [unaryEncode_append, List.prefix_append_right_inj] at h
  cases ρ with
  | nil => simp at h
  | cons a τ' =>
    obtain ⟨t, ht⟩ := h
    rw [unaryEncode_cons, unaryBlock_def, List.append_assoc, List.singleton_append] at ht
    have hlen := (List.replicate_prefix_of_append_cons_eq (by decide) ht.symm).length_le
    exact ⟨a, τ', rfl, by simpa using hlen⟩

example (a : ℕ) (σ : List ℕ) : decodeUnary (unaryEncode (a :: σ)) = (a :: σ, 0) := by simp
example (σ τ : List ℕ) : decodeUnary (unaryEncode (σ ++ τ)) = (σ ++ τ, 0) := by simp
example (a k : ℕ) (σ : List ℕ) :
    decodeUnary (unaryEncode (a :: σ) ++ List.replicate k true) = (a :: σ, k) := by simp
example (k : ℕ) (σ τ : List ℕ) :
    decodeUnary (unaryEncode (σ ++ τ) ++ List.replicate k true) = (σ ++ τ, k) := by simp
example (a : ℕ) (σ τ : List ℕ) : (unaryEncode (a :: σ) = unaryEncode τ) ↔ a :: σ = τ := by simp
example (σ τ ρ : List ℕ) : (unaryEncode (σ ++ τ) = unaryEncode ρ) ↔ σ ++ τ = ρ := by simp
example (a : ℕ) (σ τ : List ℕ) : (unaryEncode (a :: σ) <+: unaryEncode τ) ↔ a :: σ <+: τ := by simp
example (σ τ ρ : List ℕ) : (unaryEncode (σ ++ τ) <+: unaryEncode ρ) ↔ σ ++ τ <+: ρ := by simp
example (a b : ℕ) : (unaryBlock a = unaryBlock b) ↔ a = b := by simp
example (a b : ℕ) (u v : List Bool) :
    (unaryBlock a ++ u = unaryBlock b ++ v) ↔ a = b ∧ u = v := by simp
example (b : ℕ) : (unaryBlock 0 = unaryBlock b) ↔ 0 = b := by simp
example (a b : ℕ) : (unaryBlock (a + 1) = unaryBlock b) ↔ a + 1 = b := by simp
example (b : ℕ) (u v : List Bool) :
    (unaryBlock 0 ++ u = unaryBlock b ++ v) ↔ 0 = b ∧ u = v := by simp
example (a b : ℕ) (u v : List Bool) :
    (unaryBlock (a + 1) ++ u = unaryBlock b ++ v) ↔ a + 1 = b ∧ u = v := by simp
example : decodeUnary (unaryEncode []) = ([], 0) := by simp
example (k : ℕ) : decodeUnary (unaryEncode [] ++ List.replicate k true) = ([], k) := by simp
example (τ : List ℕ) : (unaryEncode [] = unaryEncode τ) ↔ τ = [] := by simp
example (σ : List ℕ) : (unaryEncode σ = unaryEncode []) ↔ σ = [] := by simp
example (σ : List ℕ) : (unaryEncode σ <+: unaryEncode []) ↔ σ = [] := by simp
example (τ : List ℕ) : unaryEncode [] <+: unaryEncode τ := by simp

end TauCeti.BitString
