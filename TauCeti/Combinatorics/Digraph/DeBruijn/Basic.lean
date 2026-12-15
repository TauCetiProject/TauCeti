/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Data.Fin.Tuple.Basic

/-!
# De Bruijn graphs and their adjacency powers

The de Bruijn multidigraph on words of length `n` has one outgoing arrow for each
letter: delete the first letter and append the chosen letter. Arrow multiplicities
matter at `n = 0`, where the unique empty word has one loop for each letter.

After reading `n` letters, the register contains precisely those letters, independently
of its initial word. Consequently the `n`th power of the adjacency matrix is the
all-ones matrix. More generally, an entry of any adjacency power counts the input
words taking one register state to another. These identities supply the walk counts
used in enumerating de Bruijn sequences.

The graph and power identity follow R. P. Stanley, *Topics in Algebraic Combinatorics*,
draft of 1 February 2013, Example 10.8 and Lemma 10.9, pp. 195–197, with an arbitrary
finite alphabet in place of the two-letter alphabet.
-/

public section

open Finset

namespace TauCeti.DeBruijn

variable {α : Type*} {n : ℕ}

/-- Delete the first letter of a word and append the input letter. On an empty
word the state stays empty, but different inputs still specify different arrows. -/
def step (u : Fin n → α) (a : α) : Fin n → α :=
  Fin.tail (Fin.snoc u a : Fin (n + 1) → α)

/-- The defining shift-register formula: append the input and drop the first entry. -/
theorem step_def (u : Fin n → α) (a : α) :
    step u a = Fin.tail (Fin.snoc u a : Fin (n + 1) → α) := (rfl)

/-- Shifting the empty register leaves its state unchanged. -/
@[simp] theorem step_zero (u : Fin 0 → α) (a : α) : step u a = u :=
  Subsingleton.elim _ _

/-- On a nonempty register, shifting drops the first letter and appends the input. -/
@[simp] theorem step_succ (u : Fin (n + 1) → α) (a : α) :
    step u a = Fin.snoc (Fin.tail u) a :=
  Fin.tail_snoc u a

/-- Reading a word as long as the register replaces its entire contents. -/
@[simp] theorem foldl_step_ofFn (u v : Fin n → α) :
    (List.ofFn v).foldl step u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, step_succ]
    rw [← List.foldl_hom Fin.tail (g₁ := step) (g₂ := step)
      (fun u a ↦ by simpa only [step] using (congrArg Fin.tail (step_succ u a)).symm), ih]
    simpa only [Fin.init_def] using (Fin.snoc_init_self v)

/-- After reading the input `l`, the register holds the last `n` letters of its initial
contents followed by `l`. -/
theorem foldl_step_apply (u : Fin n → α) (l : List α) (j : Fin n) :
    l.foldl step u j = (List.ofFn u ++ l)[l.length + j]'(by simp; omega) := by
  have hL : l.foldl step u = (List.ofFn u ++ l).foldl step u := by
    rw [List.foldl_append, foldl_step_ofFn]
  have hd : (List.ofFn u ++ l).drop l.length =
      List.ofFn fun i : Fin n ↦ (List.ofFn u ++ l)[l.length + i]'(by simp; omega) := by
    apply List.ext_getElem <;> simp
  conv_lhs =>
    rw [hL, ← List.take_append_drop l.length (List.ofFn u ++ l), List.foldl_append, hd,
      foldl_step_ofFn]

section Finite

variable [Fintype α] [DecidableEq α]

/-- The adjacency matrix of the de Bruijn multidigraph on words of length `n`.
Each letter contributes one arrow from `u` to `step u a`, including parallel loops
when `n = 0`. -/
def adjacency (n : ℕ) : Matrix (Fin n → α) (Fin n → α) ℕ :=
  fun u v ↦ ∑ a : α, if step u a = v then 1 else 0

/-- An adjacency entry counts the letters giving that transition. -/
theorem adjacency_apply (u v : Fin n → α) :
    adjacency n u v = ∑ a : α, if step u a = v then 1 else 0 := (rfl)

/-- At the empty register all letters give loops at the single vertex. -/
@[simp] theorem adjacency_zero (u v : Fin 0 → α) :
    adjacency 0 u v = Fintype.card α := by
  simp [adjacency_apply, Subsingleton.elim u v]

/-- For nonempty registers there is one arrow exactly when the last `n` letters
of the source agree with the first `n` letters of the target. -/
@[simp] theorem adjacency_succ (u v : Fin (n + 1) → α) :
    adjacency (n + 1) u v = if Fin.tail u = Fin.init v then 1 else 0 := by
  have h (a : α) : step u a = v ↔ Fin.tail u = Fin.init v ∧ a = v (Fin.last n) := by
    calc
      step u a = v ↔
          Fin.snoc (Fin.tail u) a = Fin.snoc (Fin.init v) (v (Fin.last n)) := by
        rw [step_succ, Fin.snoc_init_self]
      _ ↔ _ := Fin.snoc_inj
  by_cases huv : Fin.tail u = Fin.init v <;>
    simp only [adjacency_apply, h, huv] <;> simp

/-- Left multiplication by the adjacency matrix sums over the possible next letters. -/
theorem adjacency_mul_apply (M : Matrix (Fin n → α) (Fin n → α) ℕ)
    (u v : Fin n → α) :
    (adjacency (α := α) n * M) u v = ∑ a : α, M (step u a) v := by
  simp only [Matrix.mul_apply, adjacency_apply, sum_mul]
  rw [sum_comm]
  simp

/-- Each vertex has one outgoing arrow per letter, counted with multiplicity. -/
@[simp] theorem sum_adjacency_row (u : Fin n → α) :
    ∑ v, adjacency n u v = Fintype.card α := by
  simp only [adjacency_apply]
  rw [sum_comm]
  simp

/-- Each vertex has incoming degree `Fintype.card α`, counting multiplicity.
For a nonempty target, its predecessors are indexed by their first letter.
In particular the de Bruijn multidigraph is balanced, including its loops. -/
@[simp] theorem sum_adjacency_column (v : Fin n → α) :
    ∑ u, adjacency n u v = Fintype.card α := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ α).sum_comp,
      Fintype.sum_prod_type]
    simp [adjacency_succ, Fin.consEquiv_apply]

/-- An adjacency power counts input words whose successive shifts end at the
specified target. Since each input letter chooses one arrow, these are precisely
the walks of the given length. -/
theorem adjacency_pow_apply (t : ℕ) (u v : Fin n → α) :
    (adjacency (α := α) n ^ t) u v =
      ∑ w : Fin t → α, if (List.ofFn w).foldl step u = v then 1 else 0 := by
  induction t generalizing u with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', adjacency_mul_apply]
    simp only [ih]
    rw [← Fintype.sum_prod_type (fun w : α × (Fin t → α) ↦
      if (List.ofFn w.2).foldl step (step u w.1) = v then 1 else 0)]
    exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t + 1) ↦ α) _ _ fun w ↦ by
      simp [Fin.consEquiv_apply, List.ofFn_succ]

/-- There is exactly one length-`n` walk between each pair of length-`n` words:
the `n`th adjacency power is the all-ones matrix. This includes the empty register,
where the zeroth power of the one-by-one matrix is one. -/
@[simp] theorem adjacency_pow_length :
    adjacency (α := α) n ^ n = Matrix.of (fun _ _ ↦ 1) := by
  ext u v
  simp [adjacency_pow_apply]

end Finite

end TauCeti.DeBruijn
