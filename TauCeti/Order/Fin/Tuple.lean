/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.PiLex

/-!
# Order properties on tuples

This file complements `Mathlib.Order.Fin.Tuple` with results on `Fin.snoc`, on
prepending `⊥` to a monotone tuple, and on factorizations of monotone tuples through intermediate
tuples.

## Main results

* `Fin.pi_lex_lt_snoc_snoc`: the `Fin.snoc` analogue of `Fin.pi_lex_lt_cons_cons`: comparing two
  appended dependent tuples lexicographically compares their prefixes first, and compares their
  last entries when the prefixes are equal.
* `Fin.le_snoc` and `Fin.snoc_le`: the `Fin.snoc` analogues of `Fin.le_cons` and `Fin.cons_le`,
  comparing a tuple with an appended one entry by entry.
* `Monotone.cons_le_snoc` and `Antitone.snoc_le_cons` compare consecutive entries of a
  tuple extended by bounds at both ends.
* `OrderEmbedding.snoc`: an increasing tuple `s : Fin n ↪o α` extended by a point above all of its
  entries, the increasing-tuple form of `Fin.snoc`.
* `TauCeti.monotoneFinEquivSigma`: monotone tuples of length `m` correspond to monotone tuples of
  length `m + 1` with first entry `⊥`, sorted by their last entry, by prepending `⊥`.
* `TauCeti.IntermediateSteps e` records a monotone tuple and a monotone choice of positions in it
  recovering `e`. For instance, forgetting steps of a flag in two stages selects the same ranks
  as forgetting directly along `e` (`TauCeti.IntermediateSteps.entries_retain`).

`TauCeti.IntermediateSteps` is adapted from Richard Eager's unpublished Lean formalization of
Grassmannians (`Grassmannians.Refinement.GlobalProduct`).
-/

public section

namespace Fin

/-- Lexicographic comparison of `Fin.snoc` compares the initial tuples first and compares
the last entries when the initial tuples are equal. -/
theorem pi_lex_lt_snoc_snoc {n : ℕ} {α : Fin (n + 1) → Type*}
    {x y : ∀ i : Fin n, α i.castSucc} {xₙ yₙ : α (Fin.last n)}
    (s : ∀ {i : Fin (n + 1)}, α i → α i → Prop) :
    Pi.Lex (· < ·) (@s) (Fin.snoc x xₙ) (Fin.snoc y yₙ) ↔
      Pi.Lex (· < ·) (@fun i : Fin n ↦ @s i.castSucc) x y ∨ x = y ∧ s xₙ yₙ := by
  -- Modelled on Mathlib's `Fin.pi_lex_lt_cons_cons`, splitting the quantifiers of the
  -- lexicographic order at the last index instead of the first.
  simp only [Pi.Lex, Fin.exists_fin_succ', Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).not_gt,
    lt_self_iff_false, funext_iff, false_imp_iff, true_imp_iff, and_true]

/-- A tuple is bounded above by `Fin.snoc p x` exactly when its initial part is bounded above
by `p` and its last entry by `x`. -/
theorem le_snoc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, LE (α i)] {q : ∀ i, α i}
    {p : ∀ i : Fin n, α i.castSucc} {x : α (Fin.last n)} :
    q ≤ Fin.snoc p x ↔ Fin.init q ≤ p ∧ q (Fin.last n) ≤ x := by
  simp only [Pi.le_def, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- `Fin.snoc p x` is bounded above by a tuple exactly when `p` is bounded above by its initial
part and `x` by its last entry. -/
theorem snoc_le {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, LE (α i)] {q : ∀ i, α i}
    {p : ∀ i : Fin n, α i.castSucc} {x : α (Fin.last n)} :
    Fin.snoc p x ≤ q ↔ p ≤ Fin.init q ∧ x ≤ q (Fin.last n) :=
  le_snoc (α := fun i ↦ (α i)ᵒᵈ)

end Fin

namespace OrderEmbedding

variable {α : Type*} [Preorder α] {n : ℕ}

/-- The increasing tuple `s` extended by a point `a` lying above all of its entries: the
increasing-tuple form of `Fin.snoc`. -/
def snoc (s : Fin n ↪o α) (a : α) (h : ∀ k, s k < a) : Fin (n + 1) ↪o α :=
  .ofStrictMono (Fin.snoc s a) <| by
    simpa [Fin.insertNth_last'] using
      (Fin.strictMono_insertNth_iff (Fin.last n) a s).2 ⟨s.strictMono, fun k _ ↦ h k,
        fun k hk ↦ absurd hk (Fin.castSucc_lt_last k).not_ge⟩

@[simp]
theorem coe_snoc (s : Fin n ↪o α) (a : α) (h : ∀ k, s k < a) :
    ⇑(s.snoc a h) = Fin.snoc s a :=
  (rfl)

@[simp]
theorem snoc_castSucc (s : Fin n ↪o α) (a : α) (h : ∀ k, s k < a) (k : Fin n) :
    s.snoc a h k.castSucc = s k := by
  simp

@[simp]
theorem snoc_last (s : Fin n ↪o α) (a : α) (h : ∀ k, s k < a) : s.snoc a h (Fin.last n) = a := by
  simp

end OrderEmbedding

variable {α : Type*} {m : ℕ}

/-- For a weakly increasing tuple, prepending a lower bound `a` gives a tuple bounded
above by the one obtained by appending an upper bound `b`. For the empty tuple
this comparison is exactly `a ≤ b`. -/
theorem Monotone.cons_le_snoc [Preorder α] {f : Fin m → α} {a b : α}
    (hf : Monotone f) (ha : ∀ i, a ≤ f i) (hb : ∀ i, f i ≤ b) (hab : a ≤ b) :
    (Fin.cons a f : Fin (m + 1) → α) ≤ Fin.snoc f b := by
  intro t
  cases t using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    have h : (Fin.cons a f : Fin (m + 1) → α) ≤ fun _ ↦ b := Fin.cons_le.mpr ⟨hab, hb⟩
    exact h (Fin.last m)
  | cast j =>
    have h := (Fin.liftFun_cons (a := a) (f := f) (· ≤ ·)).mpr
      ⟨ha, monotone_iff_forall_lt.mp hf⟩
    simpa only [Fin.cons_succ, Fin.snoc_castSucc] using h j.castSucc_lt_succ

/-- For a weakly decreasing tuple, appending a lower bound `b` gives a tuple bounded
above by the one obtained by prepending an upper bound `a`. For the empty tuple
this comparison is exactly `b ≤ a`. -/
theorem Antitone.snoc_le_cons [Preorder α] {f : Fin m → α} {a b : α}
    (hf : Antitone f) (ha : ∀ i, f i ≤ a) (hb : ∀ i, b ≤ f i) (hba : b ≤ a) :
    (Fin.snoc f b : Fin (m + 1) → α) ≤ Fin.cons a f :=
  Monotone.cons_le_snoc (α := αᵒᵈ) hf ha hb hba

/-- A monotone tuple `f : Fin m → α` in an order with a least element is, after prepending `⊥`, a
monotone tuple `t : Fin (m + 1) → α` with first entry `⊥`. The pairs on the right-hand side record
such a `t` together with its last entry `x`. -/
def TauCeti.monotoneFinEquivSigma [Preorder α] [OrderBot α] (m : ℕ) :
    {f : Fin m → α // Monotone f} ≃
      Σ x : α, {t : Fin (m + 1) → α // Monotone t ∧ t 0 = ⊥ ∧ t (Fin.last m) = x} where
  toFun f := ⟨_, Fin.cons (α := fun _ => α) ⊥ f.val, fun i j hij => by
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_le.2 i.succ_pos)
      | succ j => simpa using f.property (Fin.succ_le_succ_iff.1 hij), rfl, rfl⟩
  invFun t := ⟨Fin.tail t.2.val, t.2.property.1.comp Fin.strictMono_succ.monotone⟩
  left_inv f := Subtype.ext (Fin.tail_cons (α := fun _ => α) ⊥ f.val)
  right_inv := by
    rintro ⟨x, t, ht, h0, rfl⟩
    have hcons : Fin.cons (α := fun _ => α) ⊥ (Fin.tail t) = t := by
      rw [← h0]
      exact Fin.cons_self_tail t
    exact Sigma.subtype_ext (congrFun hcons (Fin.last m)) hcons

/-- The first component of `TauCeti.monotoneFinEquivSigma m f` is the last entry of `f` with `⊥`
prepended. -/
@[simp]
theorem TauCeti.monotoneFinEquivSigma_apply_fst [Preorder α] [OrderBot α]
    (f : {f : Fin m → α // Monotone f}) :
    (monotoneFinEquivSigma m f).1 = (Fin.cons ⊥ f.val : Fin (m + 1) → α) (Fin.last m) :=
  (rfl)

/-- The tuple in `TauCeti.monotoneFinEquivSigma m f` is `f` with `⊥` prepended. -/
@[simp]
theorem TauCeti.coe_monotoneFinEquivSigma_apply_snd [Preorder α] [OrderBot α]
    (f : {f : Fin m → α // Monotone f}) :
    ((monotoneFinEquivSigma m f).2 : Fin (m + 1) → α) = Fin.cons ⊥ f.val :=
  (rfl)

/-- The inverse of `TauCeti.monotoneFinEquivSigma m` removes the first entry. -/
@[simp]
theorem TauCeti.coe_monotoneFinEquivSigma_symm_apply [Preorder α] [OrderBot α]
    (t : Σ x : α, {t : Fin (m + 1) → α // Monotone t ∧ t 0 = ⊥ ∧ t (Fin.last m) = x}) :
    ((monotoneFinEquivSigma m).symm t : Fin m → α) = Fin.tail t.2.val :=
  (rfl)

/-- A list of intermediate steps through which the list `e` factors. The maps are monotone
so that a position can be repeated, for instance when forgetting steps of a flag. -/
structure TauCeti.IntermediateSteps [Preorder α] (e : Fin m → α) where
  /-- Number of intermediate positions. -/
  length : ℕ
  /-- Entries of the intermediate list. -/
  entries : Fin length → α
  /-- Positions of the original entries in the intermediate list. -/
  retain : Fin m → Fin length
  /-- The intermediate list is nondecreasing. -/
  entries_mono : Monotone entries
  /-- The retained positions are nondecreasing. -/
  retain_mono : Monotone retain
  /-- Reading the retained positions recovers the original list. -/
  entries_comp_retain : entries ∘ retain = e

attribute [simp] TauCeti.IntermediateSteps.entries_comp_retain

/-- The entry at the retained position of `i` is the original entry `e i`. -/
@[simp] theorem TauCeti.IntermediateSteps.entries_retain [Preorder α] {e : Fin m → α}
    (d : TauCeti.IntermediateSteps e) (i : Fin m) : d.entries (d.retain i) = e i := by
  rw [← Function.comp_apply (f := d.entries) (g := d.retain), d.entries_comp_retain]
