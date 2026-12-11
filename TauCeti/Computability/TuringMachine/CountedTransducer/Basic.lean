/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# A bit transducer with a unary counter

A transition table reads the input a bit at a time. It can emit a bit, copy the current tally
to the output, increment it, or delay output in a buffer. Rejecting at the end discards the
entire output.
-/

public section

namespace TauCeti.Computability.CountedTransducer

/-- An instruction to write a bit, use the unary counter, or buffer output until a flush. -/
inductive Command
  /-- Write one bit to the output. -/
  | emit (bit : Bool)
  /-- Write the current counter in unary as a run of ones. -/
  | ticks
  /-- Increase the counter by one. -/
  | bump
  /-- Buffer one bit without writing it yet. -/
  | hold (bit : Bool)
  /-- Write the buffered bits in their original order and empty the buffer. -/
  | flush

/-- The unary counter and the pending output fragment, held in reverse order. -/
@[ext]
structure Memory where
  /-- Current value of the unary counter. -/
  count : ℕ
  /-- Bits awaiting a flush, with the latest bit at the head. -/
  held : List Bool

/-- Execute a transition, returning the updated memory and the bits written. -/
def Command.execute : List Command → Memory → Memory × List Bool
  | [], n => (n, [])
  | .emit b :: cs, n =>
    let a := execute cs n
    (a.1, b :: a.2)
  | .ticks :: cs, n =>
    let a := execute cs n
    (a.1, List.replicate n.count true ++ a.2)
  | .bump :: cs, n => execute cs { n with count := n.count + 1 }
  | .hold b :: cs, n => execute cs { n with held := b :: n.held }
  | .flush :: cs, n =>
    let a := execute cs { n with held := [] }
    (a.1, n.held.reverse ++ a.2)

@[simp]
theorem Command.execute_nil (m : Memory) : execute [] m = (m, []) := (rfl)

@[simp]
theorem Command.execute_emit (b : Bool) (cs : List Command) (m : Memory) :
    execute (.emit b :: cs) m = ((execute cs m).1, b :: (execute cs m).2) := (rfl)

@[simp]
theorem Command.execute_ticks (cs : List Command) (m : Memory) :
    execute (.ticks :: cs) m = ((execute cs m).1, List.replicate m.count true ++
      (execute cs m).2) := (rfl)

@[simp]
theorem Command.execute_bump (cs : List Command) (m : Memory) :
    execute (.bump :: cs) m = execute cs { m with count := m.count + 1 } := (rfl)

@[simp]
theorem Command.execute_hold (b : Bool) (cs : List Command) (m : Memory) :
    execute (.hold b :: cs) m = execute cs { m with held := b :: m.held } := (rfl)

@[simp]
theorem Command.execute_flush (cs : List Command) (m : Memory) :
    execute (.flush :: cs) m = ((execute cs { m with held := [] }).1,
      m.held.reverse ++ (execute cs { m with held := [] }).2) := (rfl)

/-- Execute the first command and concatenate its output with that of the remaining commands. -/
theorem Command.execute_cons (c : Command) (cs : List Command) (m : Memory) :
    execute (c :: cs) m =
      let step := execute [c] m
      let rest := execute cs step.1
      (rest.1, step.2 ++ rest.2) := by
  cases c <;> simp

/-- Each command increases the combined tally and buffer length by at most one. -/
theorem Command.execute_space_le (cs : List Command) (m : Memory) :
    (execute cs m).1.count + (execute cs m).1.held.length ≤
      m.count + m.held.length + cs.length := by
  induction cs generalizing m with
  | nil => simp [execute]
  | cons c cs ih =>
    rcases m with ⟨k, held⟩
    cases c with
    | emit b | ticks => simpa [execute, Nat.add_assoc] using (ih ⟨k, held⟩).step
    | bump =>
      simpa [execute, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih ⟨k + 1, held⟩
    | hold b =>
      simpa [execute, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih ⟨k, b :: held⟩
    | flush =>
      have h := ih ⟨k, []⟩
      simp only [List.length_nil, Nat.add_zero] at h
      simp only [execute, List.length_cons]
      omega

/-- If the initial counter, buffer length and command count total at most `N`, the output
has length at most `cs.length * (N + 1)`. -/
theorem Command.length_execute_le (cs : List Command) (m : Memory) {N : ℕ}
    (h : m.count + m.held.length + cs.length ≤ N) :
    (execute cs m).2.length ≤ cs.length * (N + 1) := by
  induction cs generalizing m with
  | nil => simp [execute]
  | cons c cs ih =>
    rcases m with ⟨k, held⟩
    simp only [List.length_cons] at h
    have h' : k + held.length + cs.length ≤ N := by omega
    cases c with
    | emit b | ticks =>
      have ht := ih ⟨k, held⟩ h'
      simp only [execute, List.length_cons, List.length_append, List.length_replicate,
        Nat.succ_mul]
      omega
    | bump =>
      apply Nat.le_trans (ih ⟨k + 1, held⟩ (by dsimp; omega))
      simp [Nat.succ_mul]
    | hold b =>
      apply Nat.le_trans (ih ⟨k, b :: held⟩ (by dsimp; omega))
      simp [Nat.succ_mul]
    | flush =>
      have ht := ih ⟨k, []⟩ (by dsimp; omega)
      simp only [execute, List.length_append, List.length_reverse, List.length_cons, Nat.succ_mul]
      omega

/-- A control table with an initial state and an acceptance test at end of input. -/
@[ext]
structure Machine (Q : Type) where
  /-- State before reading the first bit. -/
  initial : Q
  /-- State after reading one bit. -/
  next : Q → Bool → Q
  /-- Commands executed on reading one bit. -/
  commands : Q → Bool → List Command
  /-- Test for a complete input. -/
  accept : Q → Bool

/-- Translate a suffix from a given control state and counter, failing on incomplete input. -/
def Machine.runFrom {Q : Type} (M : Machine Q) : Q → Memory → List Bool → Option (List Bool)
  | q, _, [] => if M.accept q then some [] else none
  | q, n, b :: bs =>
    let a := Command.execute (M.commands q b) n
    (M.runFrom (M.next q b) a.1 bs).map (a.2 ++ ·)

@[simp]
theorem Machine.runFrom_nil {Q : Type} (M : Machine Q) (q : Q) (m : Memory) :
    M.runFrom q m [] = if M.accept q then some [] else none := (rfl)

theorem Machine.runFrom_cons {Q : Type} (M : Machine Q) (q : Q) (m : Memory) (b : Bool)
    (bs : List Bool) :
    M.runFrom q m (b :: bs) =
      let a := Command.execute (M.commands q b) m
      (M.runFrom (M.next q b) a.1 bs).map (a.2 ++ ·) := (rfl)

/-- Successful translation finishes in an accepting control state. -/
theorem Machine.accept_foldl_of_runFrom {Q : Type} (M : Machine Q) {q : Q} {m bits out}
    (h : M.runFrom q m bits = some out) : M.accept (bits.foldl M.next q) = true := by
  induction bits generalizing q m out with
  | nil =>
    cases ha : M.accept q <;> simp_all [Machine.runFrom_nil]
  | cons b bits ih =>
    rw [Machine.runFrom_cons] at h
    obtain ⟨_, hrest, _⟩ := Option.map_eq_some_iff.mp h
    exact ih hrest

/-- Translate a bit string, returning the empty string on failure. -/
def Machine.run {Q : Type} (M : Machine Q) (bits : List Bool) : List Bool :=
  (M.runFrom M.initial ⟨0, []⟩ bits).getD []

theorem Machine.run_def {Q : Type} (M : Machine Q) (bits : List Bool) :
    M.run bits = (M.runFrom M.initial ⟨0, []⟩ bits).getD [] := (rfl)

end TauCeti.Computability.CountedTransducer
