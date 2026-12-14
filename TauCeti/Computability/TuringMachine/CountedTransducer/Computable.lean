/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.CountedTransducer.Basic
public import TauCeti.Computability.PolyTime
import TauCeti.Computability.TuringMachine.Scan
import Mathlib.Tactic.DeriveFintype

/-!
# Polynomial-time realization of a counted transducer

The counter is a stack of ones. A copying scan writes its contents to the output and restores
the counter. A pending fragment is flushed by two stack transfers. Each transition executes
a bounded number of commands, and each command copies at most linearly many bits.
-/

public section

namespace TauCeti.Computability.CountedTransducer

open Function Turing.TM2

private inductive Stack
  | input | out | tally | buffer | tmp
  deriving DecidableEq, Fintype

open Stack

private abbrev Pgm (Q : Type) := Program (fun _ : Stack => Bool) (Q × Option Bool)
private abbrev Stacks := Stack → List Bool

private def stackData (x o c h t : List Bool) : Stacks
  | .input => x
  | .out => o
  | .tally => c
  | .buffer => h
  | .tmp => t

@[simp] private theorem set_input (x o c h t a : List Bool) :
    update (stackData x o c h t) input a = stackData a o c h t := by funext k; cases k <;> rfl

@[simp] private theorem set_out (x o c h t a : List Bool) :
    update (stackData x o c h t) out a = stackData x a c h t := by funext k; cases k <;> rfl

@[simp] private theorem set_tally (x o c h t a : List Bool) :
    update (stackData x o c h t) tally a = stackData x o a h t := by funext k; cases k <;> rfl

@[simp] private theorem set_buffer (x o c h t a : List Bool) :
    update (stackData x o c h t) buffer a = stackData x o c a t := by funext k; cases k <;> rfl

@[simp] private theorem set_tmp (x o c h t a : List Bool) :
    update (stackData x o c h t) tmp a = stackData x o c h a := by funext k; cases k <;> rfl

variable {Q : Type}

private def contents (x o : List Bool) (m : Memory) :=
  stackData x o (List.replicate m.count true) m.held []

private def copyCounter : Pgm Q :=
  .seq (Program.transfer tally tmp false)
    (Program.scan tmp (fun s b => (s.1, b)) (fun s => s.2.isSome)
      (.instruction (.push out (fun _ => true) (.push tally (fun _ => true) .halt))))

private theorem eval_copyCounter (q : Q) (r : Option Bool) (x o : List Bool) (m : Memory) :
    ∃ n ≤ 6 * m.count + 4, Program.Eval copyCounter ((q, r), contents x o m) n
      ((q, none), contents x (List.replicate m.count true ++ o) m) := by
  obtain ⟨n₁, hn₁, h₁⟩ := Program.eval_transfer (src := tally) (dst := tmp) (by decide)
    false q r (contents x o m)
  simp only [contents, set_tally, set_tmp, stackData, List.reverse_replicate,
    List.append_nil, List.length_replicate] at h₁ hn₁
  let R : ℕ → List Bool → Program.Store (fun _ : Stack => Bool) (Q × Option Bool) → Prop :=
    fun k xs s => ∃ a, s = ((q, a), stackData x (List.replicate k true ++ o)
      (List.replicate k true) m.held xs)
  have hbody (k : ℕ) (b : Bool) (xs : List Bool) (s) (hs : R k (b :: xs) s) :
      ∃ n ≤ 1, ∃ t, R (k + 1) xs t ∧
        Program.Eval (.instruction (.push out (fun _ => true) (.push tally (fun _ => true) .halt)))
          ((s.1.1, some b), update s.2 tmp xs) n t := by
    obtain ⟨a, rfl⟩ := hs
    refine ⟨1, le_rfl, _, ⟨some b, rfl⟩, Program.Eval.instruction_of_execute ?_⟩
    simp [Stmt.execute_def, stepAux, List.replicate_succ, stackData]
  have hstart : R 0 (List.replicate m.count true)
      ((q, none), stackData x o [] m.held (List.replicate m.count true)) := by
    exact ⟨none, rfl⟩
  obtain ⟨n₂, hn₂, t, ht, h₂⟩ := Program.eval_scan (Γ := fun _ : Stack => Bool)
    (σ := Q × Option Bool) tmp (fun s b => (s.1, b)) (fun s => s.2.isSome) _
    (fun k _ => k + 1) 1 R (fun _ _ _ _ => rfl) (by rintro _ _ _ ⟨_, rfl⟩; rfl) hbody hstart
  obtain ⟨a, rfl⟩ := ht
  simp only [List.foldl_add_const, List.length_replicate, Nat.one_mul, Nat.zero_add] at h₂ hn₂
  exact ⟨n₂ + n₁, by omega, .seq h₁ h₂⟩

private def flushBuffer : Pgm Q :=
  .seq (Program.transfer buffer tmp false) (Program.transfer tmp out false)

private theorem eval_flushBuffer (q : Q) (r : Option Bool) (x o : List Bool) (m : Memory) :
    ∃ n ≤ 6 * m.held.length + 4, Program.Eval flushBuffer ((q, r), contents x o m) n
      ((q, none), contents x (m.held ++ o) { m with held := [] }) := by
  obtain ⟨n₁, hn₁, h₁⟩ := Program.eval_transfer (src := buffer) (dst := tmp) (by decide)
    false q r (contents x o m)
  obtain ⟨n₂, hn₂, h₂⟩ := Program.eval_transfer (src := tmp) (dst := out) (by decide)
    false q none (stackData x o (List.replicate m.count true) [] m.held.reverse)
  simp only [contents, set_buffer, set_tmp, set_out, stackData, List.reverse_reverse,
    List.append_nil, List.length_reverse] at hn₁ hn₂ h₁ h₂
  exact ⟨n₂ + n₁, by omega, .seq h₁ h₂⟩

private def instruction : Command → Pgm Q
  | .emit b => .instruction (.push out (fun _ => b) .halt)
  | .bump => .instruction (.push tally (fun _ => true) .halt)
  | .hold b => .instruction (.push buffer (fun _ => b) .halt)
  | .ticks => copyCounter
  | .flush => flushBuffer

private theorem eval_instruction (c : Command) (q : Q) (r : Option Bool) (x o : List Bool)
    (m : Memory) :
    let step := Command.execute [c] m
    ∃ n ≤ 6 * (m.count + m.held.length) + 4, ∃ a, Program.Eval (instruction c)
      ((q, r), contents x o m) n
        ((q, a), contents x (step.2.reverse ++ o) step.1) := by
  cases c with
  | ticks =>
    obtain ⟨n, hn, he⟩ := eval_copyCounter q r x o m
    refine ⟨n, by omega, none, ?_⟩
    simpa only [instruction, Command.execute_ticks, Command.execute_nil, List.append_nil,
      List.reverse_replicate] using he
  | flush =>
    obtain ⟨n, hn, he⟩ := eval_flushBuffer q r x o m
    refine ⟨n, by omega, none, ?_⟩
    simpa only [instruction, Command.execute_flush, Command.execute_nil, List.append_nil,
      List.reverse_reverse] using he
  | emit b | bump | hold b =>
    refine ⟨1, by omega, r, Program.Eval.instruction_of_execute ?_⟩
    simp [Stmt.execute_def, stepAux, contents, stackData, List.replicate_succ]

private def commands (next : Q) : List Command → Pgm Q
  | [] => .instruction (.load (fun _ => (next, none)) .halt)
  | c :: cs => .seq (instruction c) (commands next cs)

private theorem eval_commands (next q : Q) (x : List Bool) (N : ℕ) (cs : List Command)
    (m : Memory) (o : List Bool) (r : Option Bool) (h : m.count + m.held.length + cs.length ≤ N) :
    let a := Command.execute cs m
    ∃ n ≤ cs.length * (6 * N + 4) + 1, Program.Eval (commands next cs)
      ((q, r), contents x o m) n ((next, none), contents x (a.2.reverse ++ o) a.1) := by
  induction cs generalizing m o r with
  | nil =>
    refine ⟨1, by simp, Program.Eval.instruction_of_execute ?_⟩
    simp [Stmt.execute_def, stepAux]
  | cons c cs ih =>
    let step := Command.execute [c] m
    have hs : step.1.count + step.1.held.length + cs.length ≤ N := by
      have hsize := Command.execute_space_le [c] m
      dsimp only [step]
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hsize h
      omega
    obtain ⟨n, hn, a, he⟩ := eval_instruction c q r x o m
    obtain ⟨k, hk, ht⟩ := ih step.1 (step.2.reverse ++ o) a hs
    refine ⟨k + n, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [Command.execute_cons]
      simpa only [commands, List.reverse_append, List.append_assoc] using he.seq ht

private def dispatch [DecidableEq Q] (M : Machine Q) : List (Q × Bool) → Pgm Q
  | [] => .instruction .halt
  | i :: is => .branch (fun s => decide (s = (i.1, some i.2)))
      (commands (M.next i.1 i.2) (M.commands i.1 i.2)) (dispatch M is)

private theorem eval_dispatch [DecidableEq Q] (M : Machine Q) (is : List (Q × Bool))
    (q : Q) (b : Bool) (hmem : (q, b) ∈ is) (K N : ℕ)
    (x o : List Bool) (m : Memory) (hK : (M.commands q b).length ≤ K)
    (hN : m.count + m.held.length + K ≤ N) :
    let a := Command.execute (M.commands q b) m
    ∃ n ≤ is.length + K * (6 * N + 4) + 1, Program.Eval (dispatch M is)
      ((q, some b), contents x o m) n
      ((M.next q b, none), contents x (a.2.reverse ++ o) a.1) := by
  induction is with
  | nil => simp at hmem
  | cons i is ih =>
    by_cases hi : (q, b) = i
    · subst i
      obtain ⟨n, hn, he⟩ := eval_commands (M.next q b) q x N (M.commands q b) m o (some b)
        (by omega)
      have hk := Nat.mul_le_mul_right (6 * N + 4) hK
      exact ⟨n + 1, by simp only [List.length_cons]; omega, .branch_true (by simp) he⟩
    · obtain ⟨n, hn, he⟩ := ih ((List.mem_cons.mp hmem).resolve_left hi)
      refine ⟨n + 1, by simp only [List.length_cons]; omega, .branch_false ?_ he⟩
      rcases i with ⟨u, c⟩
      simpa using hi

private def readInput [DecidableEq Q] (M : Machine Q) (rows : List (Q × Bool)) : Pgm Q :=
  Program.scan input (fun s b => (s.1, b)) (fun s => s.2.isSome) (dispatch M rows)

private theorem eval_readInput [DecidableEq Q] (M : Machine Q) (rows : List (Q × Bool))
    (complete : ∀ i, i ∈ rows) (K : ℕ) (bounded : ∀ q b, (M.commands q b).length ≤ K)
    (bits : List Bool) :
    let N := (bits.length + 1) * K
    let C := K * (N + 1)
    ∃ n ≤ (rows.length + K * (6 * N + 4) + 3) * bits.length + 2, ∃ q m o,
      m.count + m.held.length ≤ bits.length * K ∧ o.length ≤ bits.length * C ∧
      M.run bits = (if M.accept q then o.reverse else []) ∧
      Program.Eval (readInput M rows) ((M.initial, none), contents bits [] ⟨0, []⟩) n
        ((q, none), contents [] o m) := by
  let N := (bits.length + 1) * K
  let C := K * (N + 1)
  let R : Unit → List Bool → Program.Store (fun _ : Stack => Bool) (Q × Option Bool) → Prop :=
    fun _ xs s => ∃ q m o r, s = ((q, r), contents xs o m) ∧
      m.count + m.held.length + xs.length * K ≤ bits.length * K ∧
      o.length + xs.length * C ≤ bits.length * C ∧
      M.runFrom M.initial ⟨0, []⟩ bits = (M.runFrom q m xs).map (o.reverse ++ ·)
  have hsrc (u : Unit) (xs : List Bool) (s) (hs : R u xs s) : s.2 input = xs := by
    obtain ⟨q, m, o, r, rfl, _⟩ := hs
    rfl
  have hbody (u : Unit) (b : Bool) (xs : List Bool) (s) (hs : R u (b :: xs) s) :
      ∃ n ≤ rows.length + K * (6 * N + 4) + 1, ∃ t, R () xs t ∧
        Program.Eval (dispatch M rows) ((s.1.1, some b), update s.2 input xs) n t := by
    obtain ⟨q, m, o, r, rfl, hm, ho, h⟩ := hs
    rw [List.length_cons, Nat.succ_mul] at hm ho
    have hN : m.count + m.held.length + K ≤ N := by
      dsimp only [N]
      rw [Nat.succ_mul]
      omega
    obtain ⟨n, hn, he⟩ := eval_dispatch M rows q b (complete _) K N xs o m (bounded q b) hN
    let a := Command.execute (M.commands q b) m
    have hspace : a.1.count + a.1.held.length ≤ m.count + m.held.length + (M.commands q b).length :=
      Command.execute_space_le _ _
    have hout : a.2.length ≤ C :=
      (Command.length_execute_le _ _ (by have := bounded q b; omega : _ ≤ N)).trans
        (Nat.mul_le_mul_right _ (bounded q b))
    refine ⟨n, hn, _, ⟨M.next q b, a.1, a.2.reverse ++ o, none, rfl, ?_, ?_, ?_⟩, ?_⟩
    · have := bounded q b
      omega
    · simp only [List.length_append, List.length_reverse]
      omega
    · rw [h, Machine.runFrom_cons]
      simp only [Option.map_map, List.reverse_append, List.reverse_reverse]
      congr 1
      funext w
      simp [List.append_assoc, a]
    · simpa only [contents, set_input] using he
  have hstart : R () bits ((M.initial, none), contents bits [] ⟨0, []⟩) := by
    refine ⟨M.initial, ⟨0, []⟩, [], none, rfl, by simp, by simp, ?_⟩
    simp
  obtain ⟨n, hn, t, ht, he⟩ := Program.eval_scan (Γ := fun _ : Stack => Bool)
    (σ := Q × Option Bool) input (fun s b => (s.1, b)) (fun s => s.2.isSome) _
    (fun _ _ => ()) _ R (fun _ _ _ _ => rfl) hsrc hbody (a := ()) hstart
  obtain ⟨q, m, o, r, rfl, hm, ho, h⟩ := ht
  refine ⟨n, hn, q, m, o, by simpa using hm, by simpa using ho, ?_, he⟩
  cases ha : M.accept q <;> simp [Machine.run_def, h, ha]

private def writeOutput (M : Machine Q) : Pgm Q :=
  .branch (fun s => M.accept s.1)
    (Program.transfer out input false) (Program.clear out)

private theorem eval_writeOutput (M : Machine Q) (q : Q) (o : List Bool) :
    ∃ n ≤ 3 * o.length + 3, Program.Eval (writeOutput M) ((q, none), stackData [] o [] [] []) n
      ((q, none), stackData (if M.accept q then o.reverse else []) [] [] [] []) := by
  cases h : M.accept q with
  | false =>
    obtain ⟨n, hn, ht⟩ := Program.eval_clear out q none (stackData [] o [] [] [])
    refine ⟨n + 1, by simpa [stackData] using Nat.succ_le_succ hn, .branch_false h ?_⟩
    simpa only [set_out, h, Bool.false_eq_true, ↓reduceIte] using ht
  | true =>
    obtain ⟨n, hn, ht⟩ := Program.eval_transfer (src := out) (dst := input) (by decide)
      false q none (stackData [] o [] [] [])
    refine ⟨n + 1, by simpa [stackData] using Nat.succ_le_succ hn, .branch_true h ?_⟩
    simpa only [set_out, set_input, stackData, List.append_nil, h, ↓reduceIte] using ht

private def finish (M : Machine Q) : Pgm Q :=
  .seq (Program.clear tally) <| .seq (Program.clear buffer) <|
    .seq (writeOutput M) (.instruction (.load (fun _ => (M.initial, none)) .halt))

private theorem eval_finish (M : Machine Q) (q : Q) (m : Memory) (o : List Bool) :
    ∃ n ≤ 3 * (m.count + m.held.length + o.length) + 10,
      Program.Eval (finish M) ((q, none), contents [] o m) n
        ((M.initial, none), update (fun _ => []) input (if M.accept q then o.reverse else [])) := by
  obtain ⟨a, ha, hea⟩ := Program.eval_clear tally q none (contents [] o m)
  obtain ⟨b, hb, heb⟩ := Program.eval_clear buffer q none (stackData [] o [] m.held [])
  obtain ⟨c, hc, hec⟩ := eval_writeOutput M q o
  simp only [contents, stackData, List.length_replicate] at ha
  simp only [stackData] at hb
  simp only [contents, set_tally] at hea
  simp only [set_buffer] at heb
  refine ⟨_, ?_, .seq hea (.seq heb (.seq hec (Program.Eval.instruction_of_execute ?_)))⟩
  · omega
  · simp only [Stmt.execute_def, stepAux, Prod.mk.injEq, true_and]
    funext k
    cases k <;> rfl


/-- A finite counted transducer computes its output in polynomial time on a TM2 machine. -/
theorem Machine.isPolyTime_run [Finite Q] (M : Machine Q) : IsPolyTime M.run := by
  classical
  let _ := Fintype.ofFinite Q
  let rows := (Finset.univ : Finset (Q × Bool)).toList
  let K := (Finset.univ : Finset (Q × Bool)).sup (fun i => (M.commands i.1 i.2).length)
  have bounded (q : Q) (b : Bool) : (M.commands q b).length ≤ K :=
    Finset.le_sup (f := fun i : Q × Bool => (M.commands i.1 i.2).length) (Finset.mem_univ (q, b))
  let X : Polynomial ℕ := Polynomial.X
  let k : Polynomial ℕ := Polynomial.C K
  let N := (X + 1) * k
  let c := k * (N + 1)
  let p := (Polynomial.C rows.length + k * (6 * N + 4) + 3) * X + 2 +
    3 * (X * k + X * c) + 10
  apply isPolyTime_iff.mpr
  apply Exists.nonempty
  apply Program.exists_tm2ComputableInPolyTime (.seq (readInput M rows) (finish M))
    input input (M.initial, none) id id _ p
  intro bits
  obtain ⟨s, hs, q, m, o, hm, ho, houtput, he⟩ :=
    eval_readInput M rows (by simp [rows]) K bounded bits
  obtain ⟨t, ht, hf⟩ := eval_finish M q m o
  have hinit : contents bits [] ⟨0, []⟩ = update (fun _ => []) input bits := by
    funext i
    cases i <;> rfl
  rw [hinit] at he
  rw [← houtput] at hf
  refine ⟨t + s, ?_, he.seq hf⟩
  simp only [p, c, N, k, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_ofNat, id_eq, Polynomial.eval_one]
  omega

end TauCeti.Computability.CountedTransducer
