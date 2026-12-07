/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.StructuredProgram
public import TauCeti.Data.List.FoldlSuffix

/-!
# Scanning a TM2 stack

A scan pops one letter at a time and runs a body on the remaining stacks. Its specification
records the body invariant across the sequence of letters, with a bound on the TM2 steps.
-/

public section

namespace Turing.TM2.Program

open Function

variable {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]

/-- Pop a letter into the control state, then run the body followed by another pop while
`more` holds. The specification `eval_scan_suffix` consumes the original source word when
`more` detects a successful pop and the body preserves the unread source. -/
def scan (src : K) (set : σ → Option (Γ src) → σ) (more : σ → Bool)
    (body : Program Γ σ) : Program Γ σ :=
  let read := .instruction (.pop src set .halt)
  .seq read (.while more (.seq body read))

/-- A scan whose body depends on the unread suffix implements that fold in at most
(c + 2) * length + 2 steps when the body takes at most c steps per letter. The relation R describes
the control state and stacks at the beginning of each iteration, before popping its letter. -/
theorem eval_scan_suffix {α : Type} (src : K) (set : σ → Option (Γ src) → σ)
    (more : σ → Bool)
    (body : Program Γ σ) (f : α → Γ src → List (Γ src) → α) (c : ℕ)
    (R : α → List (Γ src) → Store Γ σ → Prop)
    (hmore : ∀ a xs s, R a xs s → more (set s.1 xs.head?) = xs.head?.isSome)
    (hsrc : ∀ a xs s, R a xs s → s.2 src = xs)
    (hbody : ∀ a x xs s, R a (x :: xs) s →
      ∃ n ≤ c, ∃ t, R (f a x xs) xs t ∧
        Eval body (set s.1 (some x), update s.2 src xs) n t)
    {a : α} {xs : List (Γ src)} {s : Store Γ σ} (hs : R a xs s) :
    ∃ n ≤ (c + 2) * xs.length + 2, ∃ t,
      R (xs.foldlSuffix f a) [] t ∧
        Eval (scan src set more body) s n (set t.1 none, t.2) := by
  let read : Stmt Γ Unit σ := .pop src set .halt
  have hread (s : Store Γ σ) (xs : List (Γ src)) (h : s.2 src = xs) :
      execute read s = (set s.1 xs.head?, update s.2 src xs.tail) := by
    simp [read, execute, h]
  have hloop (xs : List (Γ src)) (a : α) (s : Store Γ σ) (hs : R a xs s) :
      ∃ n ≤ (c + 2) * xs.length + 1, ∃ t,
        R (xs.foldlSuffix f a) [] t ∧
          Eval (.while more (.seq body (.instruction read))) (execute read s) n
            (set t.1 none, t.2) := by
    induction xs generalizing a s with
    | nil =>
      have hnil := hsrc a [] s hs
      have hupdate : update s.2 src [] = s.2 := update_eq_self_iff.mpr hnil.symm
      rw [hread _ _ hnil, List.head?_nil, List.tail_nil, hupdate, List.foldlSuffix_nil]
      exact ⟨1, by simp, s, hs, .while_false (hmore _ _ _ hs)⟩
    | cons x xs ih =>
      obtain ⟨nb, hnb, t, ht, hb⟩ := hbody a x xs s hs
      obtain ⟨nr, hnr, u, hu, hr⟩ := ih (f a x xs) t ht
      refine ⟨nr + (1 + nb + 1), ?_, u, by simpa only [List.foldlSuffix_cons] using hu, ?_⟩
      · simp only [List.length_cons, Nat.mul_succ]
        omega
      · rw [hread _ _ (hsrc _ _ _ hs)]
        exact .while_true (hmore _ _ _ hs) (.seq hb (.instruction read t)) hr
  obtain ⟨n, hn, t, ht, h⟩ := hloop xs a s hs
  exact ⟨n + 1, by omega, t, ht, .seq (.instruction read s) h⟩

/-- If the scan body implements a fold step taking at most c steps per letter, the scan
implements the entire fold in at most (c + 2) * length + 2 steps. The relation R describes
the control state and stacks at the beginning of each iteration, before popping its letter. -/
theorem eval_scan {α : Type} (src : K) (set : σ → Option (Γ src) → σ)
    (more : σ → Bool)
    (body : Program Γ σ) (f : α → Γ src → α) (c : ℕ)
    (R : α → List (Γ src) → Store Γ σ → Prop)
    (hmore : ∀ a xs s, R a xs s → more (set s.1 xs.head?) = xs.head?.isSome)
    (hsrc : ∀ a xs s, R a xs s → s.2 src = xs)
    (hbody : ∀ a x xs s, R a (x :: xs) s →
      ∃ n ≤ c, ∃ t, R (f a x) xs t ∧
        Eval body (set s.1 (some x), update s.2 src xs) n t)
    {a : α} {xs : List (Γ src)} {s : Store Γ σ} (hs : R a xs s) :
    ∃ n ≤ (c + 2) * xs.length + 2, ∃ t,
      R (xs.foldl f a) [] t ∧
        Eval (scan src set more body) s n (set t.1 none, t.2) := by
  simpa only [List.foldlSuffix_eq_foldl] using
    eval_scan_suffix src set more body (fun a x _ => f a x) c R hmore hsrc hbody hs

section Transfer

variable {A : Type}

/-- Pop the source onto the destination. The second component of the control state buffers
a letter. A destination includes a default letter for the total push instruction.
With no destination the scan simply empties the source. -/
def drain (src : K) (dest : Option (K × A)) :
    Program (fun _ : K => A) (σ × Option A) :=
  scan src (fun s o => (s.1, o)) (fun s => s.2.isSome)
    (.instruction (dest.elim .halt fun (k, default) => .push k (fun s => s.2.getD default) .halt))

/-- Transferring a stack reverses its letters onto the destination and empties the source. -/
theorem eval_drain_some {src dst : K} (hne : dst ≠ src) (default : A) (v : σ)
    (r : Option A) (S : K → List A) :
    ∃ n ≤ 3 * (S src).length + 2,
      Eval (drain src (some (dst, default))) ((v, r), S) n
        ((v, none), update (update S src []) dst ((S src).reverse ++ S dst)) := by
  let R : List A → List A → Store (fun _ : K => A) (σ × Option A) → Prop :=
    fun out xs s => s.1.1 = v ∧ s.2 = update (update S src xs) dst out
  have hsrc (out xs : List A) (s) (hs : R out xs s) : s.2 src = xs := by
    rw [hs.2, update_of_ne hne.symm, update_self]
  have hbody (out : List A) (a : A) (xs : List A) (s) (hs : R out (a :: xs) s) :
      ∃ n ≤ 1, ∃ t, R (a :: out) xs t ∧
        Eval (.instruction (.push dst (fun s : σ × Option A => s.2.getD default) .halt))
          ((s.1.1, some a), update s.2 src xs) n t := by
    refine ⟨1, le_rfl, _, ?_, Eval.instruction _ _⟩
    refine ⟨hs.1, ?_⟩
    simp only [execute, stepAux, Option.getD_some, hs.2, update_of_ne hne, update_self]
    rw [update_comm hne, update_idem, update_idem]
  have hstart : R (S dst) (S src) ((v, r), S) := by
    simp [R, update_eq_self]
  obtain ⟨n, hn, t, ht, h⟩ := eval_scan (Γ := fun _ : K => A) (σ := σ × Option A) src
    (fun s o => (s.1, o)) (fun s => s.2.isSome)
    _ (fun out a => a :: out) 1 R (fun _ _ _ _ => rfl) hsrc hbody hstart
  refine ⟨n, hn, ?_⟩
  have hfold : (S src).foldl (fun out a => a :: out) (S dst) = (S src).reverse ++ S dst :=
    List.foldl_flip_cons_eq_append'
  simpa only [drain, Option.elim_some, ht.1, ht.2, hfold] using h

/-- Moving a reversed word between two initially empty stacks restores its order. -/
theorem eval_drain_reversed (S : K → List A) {src dst : K} (hne : dst ≠ src)
    (hs : S src = []) (hd : S dst = []) (v : σ) (r : Option A) (xs : List A) (default : A) :
    ∃ n ≤ 3 * xs.length + 2,
      Eval (drain src (some (dst, default))) ((v, r), update S src xs.reverse) n
        ((v, none), update S dst xs) := by
  let T := update S src xs.reverse
  obtain ⟨n, hn, h⟩ := eval_drain_some hne default v r T
  have he : update T src [] = S := by
    dsimp only [T]
    rw [update_idem, update_eq_self_iff]
    exact hs.symm
  rw [he] at h
  exact ⟨n, by simpa only [T, update_self, List.length_reverse] using hn,
    by simpa only [T, update_self, update_of_ne hne, hd, List.reverse_reverse,
      List.append_nil] using h⟩

/-- Draining a stack with no destination empties it and preserves the other stacks. -/
theorem eval_drain_none (src : K) (v : σ) (r : Option A) (S : K → List A) :
    ∃ n ≤ 3 * (S src).length + 2,
      Eval (drain src none) ((v, r), S) n ((v, none), update S src []) := by
  let R : Unit → List A → Store (fun _ : K => A) (σ × Option A) → Prop :=
    fun _ xs s => s.1.1 = v ∧ s.2 = update S src xs
  have hsrc (a : Unit) (xs : List A) (s) (hs : R a xs s) : s.2 src = xs := by
    rw [hs.2, update_self]
  have hbody (a : Unit) (x : A) (xs : List A) (s) (hs : R a (x :: xs) s) :
      ∃ n ≤ 1, ∃ t, R a xs t ∧
        Eval (.instruction .halt) ((s.1.1, some x), update s.2 src xs) n t := by
    refine ⟨1, le_rfl, _, ?_, Eval.instruction _ _⟩
    refine ⟨hs.1, ?_⟩
    simp [execute, hs.2]
  have hstart : R () (S src) ((v, r), S) := by
    simp [R, update_eq_self]
  obtain ⟨n, hn, t, ht, h⟩ := eval_scan (Γ := fun _ : K => A) (σ := σ × Option A) src
    (fun s o => (s.1, o)) (fun s => s.2.isSome)
    _ (fun a _ => a) 1 R (fun _ _ _ _ => rfl) hsrc hbody (a := ()) hstart
  exact ⟨n, hn, by simpa only [drain, Option.elim_none, ht.1, ht.2] using h⟩

end Transfer

end Turing.TM2.Program
