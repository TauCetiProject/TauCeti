/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SAT.Encoding
public import TauCeti.Computability.SAT.ThreeSAT.Variable
public import TauCeti.Computability.TuringMachine.CountedTransducer.Computable
public import TauCeti.Logic.Propositional.ThreeCNF

/-!
# Streaming clause splitting on encoded formulas

The transducer checks the list tags and canonical binary numerals while reading the input.
It keeps one pending literal so that a clause is split only when a fourth literal arrives.
-/

public section

namespace TauCeti.Propositional.ThreeCNF

open Std.Sat

private inductive Slot
  | first | second | third | full
  deriving DecidableEq, Fintype

private def Slot.after : Slot → Slot
  | .first => .second
  | .second => .third
  | .third | .full => .full

/-- The payload records the splitter slot within a clause. -/
private abbrev Position := CNFParseState × Slot

private def next : Position → Bool → Position :=
  CNFParseState.withPayload fun phase i b =>
    match phase with
    | .clause | .done | .invalid => .first
    | .literal => if b then i else .first
    | .numeral _ => if b then i else i.after
    | .digit | .sign => i

private theorem next_literal_true (i : Slot) : next (.literal, i) true = (.sign, i) := by
  simp [next]

open Computability.CountedTransducer

private def Slot.buffered : Slot → Bool
  | .first | .second => false
  | .third | .full => true

private def write (buffered : Bool) (b : Bool) : Command :=
  if buffered then .hold b else .emit b

-- The first digit is zero. Each following unary digit contributes two one bits.
private def auxDigits : List Command :=
  [.emit true, .emit false, .emit true, .emit true, .ticks, .ticks, .emit false]

private def boundary : List Command :=
  [.emit true, .emit true] ++ auxDigits ++
  [.emit false, .emit true, .emit true, .emit false] ++ auxDigits ++ [.bump, .flush]

private def commands : Position → Bool → List Command
  | (.clause, _), b => [.emit b]
  | (.literal, _), false => [.flush, .emit false]
  | (.literal, .full), true => boundary ++ [.hold true]
  | (.literal, i), true => [write i.buffered true]
  | (.sign, i), b => [b, true, true].map (write i.buffered)
  | (.numeral _, i), b | (.digit, i), b => [write i.buffered b]
  | (.done, _), _ | (.invalid, _), _ => []

private def splitter : Machine Position :=
  ⟨(.clause, .first), next, commands, fun p => p.1 == .done⟩

@[simp] private theorem initial_splitter : splitter.initial = (.clause, .first) := (rfl)

/-- Split the clauses of a canonical CNF code, discarding the output if the parse fails. -/
def splitBits : List Bool → List Bool := splitter.run

/-- A word outside the range of the CNF encoding maps to the empty word. -/
@[simp]
theorem splitBits_of_notMem_range {bits : List Bool} (h : bits ∉ Set.range encodeCNF) :
    splitBits bits = [] := by
  rw [splitBits, Machine.run_def]
  cases hrun : splitter.runFrom splitter.initial ⟨0, []⟩ bits with
  | none => rfl
  | some w =>
    apply (h (CNFParseState.mem_range_encodeCNF_of_done Prod.fst next (by simp [next])
      splitter.initial rfl bits ?_)).elim
    exact beq_iff_eq.mp (splitter.accept_foldl_of_runFrom hrun)

private def store (buf : Bool) (m : Memory) (w : List Bool) : Memory :=
  if buf then ⟨m.count, w.reverse ++ m.held⟩ else m

private def sent (buf : Bool) (w : List Bool) : List Bool :=
  if buf then [] else w

private theorem store_append (buf : Bool) (m : Memory) (u v : List Bool) :
    store buf (store buf m u) v = store buf m (u ++ v) := by
  cases buf <;> simp [store, List.reverse_append, List.append_assoc]

private theorem sent_append (buf : Bool) (u v : List Bool) :
    sent buf (u ++ v) = sent buf u ++ sent buf v := by
  cases buf <;> simp [sent]

private theorem execute_write (buf : Bool) (xs : List Bool) (m : Memory) :
    Command.execute (xs.map (write buf)) m = (store buf m xs, sent buf xs) := by
  induction xs generalizing m with
  | nil => cases buf <;> simp [store, sent]
  | cons b xs ih => cases buf <;> simp [write, ih, store, sent, List.reverse_cons,
      List.append_assoc]

/-- A prefix translates a continuation from the indicated new state and memory. -/
private def Reads (p : Position) (m : Memory) (xs : List Bool)
    (q : Position) (m' : Memory) (w : List Bool) : Prop :=
  ∀ rest out, splitter.runFrom q m' rest = some out →
    splitter.runFrom p m (xs ++ rest) = some (w ++ out)

private theorem Reads.append {p q r m n o xs ys u v}
    (hx : Reads p m xs q n u) (hy : Reads q n ys r o v) :
    Reads p m (xs ++ ys) r o (u ++ v) := by
  intro rest out h
  simpa only [List.append_assoc] using hx _ _ (hy _ _ h)

private theorem reads_bit (p : Position) (m : Memory) (b : Bool) (m' : Memory) (w : List Bool)
    (he : Command.execute (commands p b) m = (m', w)) :
    Reads p m [b] (next p b) m' w := by
  intro rest out h
  simp only [List.singleton_append, Machine.runFrom_cons, splitter, he]
  exact congrArg (Option.map (w ++ ·)) h

private def Writes (buf : Bool) (p : Position) (xs : List Bool) (q : Position)
    (w : List Bool) : Prop :=
  ∀ m, Reads p m xs q (store buf m w) (sent buf w)

private theorem Writes.append {buf p q r xs ys u v}
    (hx : Writes buf p xs q u) (hy : Writes buf q ys r v) :
    Writes buf p (xs ++ ys) r (u ++ v) := by
  intro m
  simpa only [store_append, sent_append] using (hx m).append (hy _)

private theorem writes_bit (buf : Bool) (p : Position) (b : Bool) (w : List Bool)
    (hc : commands p b = w.map (write buf)) : Writes buf p [b] (next p b) w := by
  intro m
  exact reads_bit _ _ _ _ _ (hc ▸ execute_write buf w m)

private theorem writes_delim (i : Slot) (ds : List Bool) (c : Bool)
    (hc : ds.getLast?.getD c = true) :
    Writes i.buffered (.numeral c, i) (BitString.delim ds) (.literal, i.after)
      (BitString.delim ds) := by
  induction ds generalizing c with
  | nil =>
    have : c = true := hc
    subst c
    simpa [next] using
      writes_bit i.buffered (.numeral true, i) false [false] rfl
  | cons b ds ih =>
    have hc' : ds.getLast?.getD b = true := by
      cases ds <;> simpa [List.getLast?_cons] using hc
    have h₁ := writes_bit i.buffered (.numeral c, i) true [true] rfl
    have h₂ := writes_bit i.buffered (.digit, i) b [b] rfl
    simp only [next, CNFParseState.withPayload_apply, CNFParseState.next_numeral,
      CNFParseState.next_digit, ite_true] at h₁ h₂
    simpa only [BitString.delim_cons, List.singleton_append] using
      h₁.append (h₂.append (ih b hc'))

private theorem writes_lit (i : Slot) (l : Literal ℕ) :
    Writes i.buffered (.sign, i) (encodeLit l) (.literal, i.after)
      (encodeLit (Prod.map originalNumber id l)) := by
  have h₁ := writes_bit i.buffered (.sign, i) l.2 [l.2, true, true] rfl
  simp only [next, CNFParseState.withPayload_apply, CNFParseState.next_sign] at h₁
  simpa [encodeLit_def, Prod.map] using
    h₁.append (writes_delim i _ true (Computability.getLast?_encodeNat_getD l.1))

private abbrev entry (l : Literal ℕ) := true :: encodeLit l

private abbrev originalEntry (l : Literal ℕ) := entry (Prod.map originalNumber id l)

private theorem writes_entry {i : Slot} (hi : i ≠ .full) (l : Literal ℕ) :
    Writes i.buffered (.literal, i) (entry l) (.literal, i.after) (originalEntry l) := by
  have hm : commands (.literal, i) true = [true].map (write i.buffered) := by
    cases i <;> simp_all [commands]
  have h := writes_bit _ _ _ _ hm
  rw [next_literal_true] at h
  exact h.append (writes_lit i l)

private theorem aux_delim (k : ℕ) :
    BitString.delim (Computability.encodeNat (auxNumber k)) =
      [true, false, true, true] ++ List.replicate k true ++
        List.replicate k true ++ [false] := by
  simp [List.replicate_succ, BitString.delim_replicate_true]

private abbrev boundaryBits (k : ℕ) :=
  entry (auxNumber k, true) ++ [false, true] ++ entry (auxNumber k, false)

private theorem execute_boundary (k : ℕ) (held : List Bool) (tail : List Command) :
    Command.execute (boundary ++ tail) ⟨k, held⟩ =
      let rest := Command.execute tail ⟨k + 1, []⟩
      (rest.1, boundaryBits k ++ held.reverse ++ rest.2) := by
  simp only [boundaryBits, entry, encodeLit_def, aux_delim]
  simp [boundary, auxDigits, List.append_assoc, -List.replicate_append_replicate]

private theorem reads_split_entry (k : ℕ) (pending : List Bool) (l : Literal ℕ) :
    Reads (.literal, .full) ⟨k, pending.reverse⟩ (entry l) (.literal, .full)
      ⟨k + 1, (originalEntry l).reverse⟩ (boundaryBits k ++ pending) := by
  have hm : Command.execute (commands (.literal, .full) true) ⟨k, pending.reverse⟩ =
      (⟨k + 1, [true]⟩, boundaryBits k ++ pending) := by
    simpa only [commands, Command.execute_hold, Command.execute_nil,
      List.reverse_reverse, List.append_nil] using execute_boundary k pending.reverse [.hold true]
  have head := reads_bit _ _ _ _ _ hm
  rw [next_literal_true] at head
  have h := head.append (writes_lit .full l _)
  simpa [entry, Slot.after, Slot.buffered, store, sent, List.reverse_cons] using h

private def finishTail : ℕ → List Bool → List (Literal ℕ) → List Bool
  | _, pending, [] => pending ++ [false]
  | k, pending, d :: C =>
    boundaryBits k ++ pending ++ finishTail (k + 1) (originalEntry d) C

private theorem reads_close (i : Slot) (k : ℕ) (pending : List Bool) :
    Reads (.literal, i) ⟨k, pending.reverse⟩ [false]
      (.clause, .first) ⟨k, []⟩ (pending ++ [false]) := by
  simpa [next] using reads_bit (.literal, i) ⟨k, pending.reverse⟩ false ⟨k, []⟩
    (pending ++ [false]) (by simp [commands])

private theorem reads_full (k : ℕ) (pending : List Bool) (C : List (Literal ℕ)) :
    Reads (.literal, .full) ⟨k, pending.reverse⟩ (encodeClause C) (.clause, .first)
      ⟨k + C.length, []⟩ (finishTail k pending C) := by
  induction C generalizing pending k with
  | nil => simpa [finishTail] using reads_close .full k pending
  | cons d C ih =>
    have h := (reads_split_entry k pending d).append (ih (k + 1) (originalEntry d))
    simpa [entry, originalEntry, finishTail, Nat.add_assoc, Nat.add_comm 1] using h

private theorem clauses_splitTail (k : ℕ) (a b c : Literal ℕ) (C : List (Literal ℕ)) :
    (splitTail originalNumber auxNumber k a b (c :: C)).flatMap (fun D => true :: encodeClause D) =
      true :: (entry a ++ entry b ++ finishTail k (originalEntry c) C) := by
  induction C generalizing k a b c with
  | nil => simp [finishTail, entry, originalEntry, List.append_assoc]
  | cons d C ih =>
    simp only [splitTail_cons_cons, List.flatMap_cons]
    have h := ih (k + 1) (auxNumber k, false) (Prod.map originalNumber id c) d
    rw [h]
    simp [finishTail, boundaryBits, entry, originalEntry, List.append_assoc]

private theorem reads_clause (k : ℕ) (C : List (Literal ℕ)) :
    Reads (.clause, .first) ⟨k, []⟩ (true :: encodeClause C)
      (.clause, .first) ⟨k + (C.length - 3), []⟩
      ((splitClause originalNumber auxNumber k C).flatMap (fun D => true :: encodeClause D)) := by
  have startClause : Reads (.clause, .first) ⟨k, []⟩ [true] (.literal, .first) ⟨k, []⟩ [true] := by
    simpa [next] using reads_bit (.clause, .first) ⟨k, []⟩ true ⟨k, []⟩ [true] (by simp [commands])
  cases C with
  | nil =>
    simpa using startClause.append (reads_close .first k [])
  | cons a C =>
    have first := startClause.append (writes_entry (i := .first) (by decide) a _)
    cases C with
    | nil =>
      simpa [originalEntry, entry, Slot.buffered, store, sent] using
        first.append (reads_close .second k [])
    | cons b C =>
      have second := first.append (writes_entry (i := .second) (by decide) b _)
      cases C with
      | nil =>
        simpa [originalEntry, entry, Slot.buffered, store,
          sent, List.append_assoc] using second.append (reads_close .third k [])
      | cons c C =>
        have third := second.append (writes_entry (i := .third) (by decide) c _)
        simp only [Slot.buffered, store, sent, Bool.false_eq_true, ite_false, ite_true,
          List.append_nil, Slot.after] at third
        have h := third.append (reads_full k (originalEntry c) C)
        simpa [clauses_splitTail, originalEntry, entry, Slot.buffered, store,
          sent, List.append_assoc] using h

private theorem run_formula (k : ℕ) (F : List (List (Literal ℕ))) :
    splitter.runFrom (.clause, .first) ⟨k, []⟩ (encodeCNF F) =
      some (encodeCNF (splitFormula originalNumber auxNumber k F)) := by
  induction F generalizing k with
  | nil => simp [Machine.runFrom_cons, splitter, commands, next]
  | cons C F ih =>
    have h := reads_clause k C _ _ (ih _)
    rw [splitFormula_cons, encodeCNF_cons]
    simpa only [List.cons_append, encodeCNF_eq_flatMap, List.flatMap_append, List.append_assoc]
      using h

/-- On canonical input, streaming agrees with the list-level clause splitter. -/
@[simp]
theorem splitBits_encodeCNF (F : List (List (Literal ℕ))) :
    splitBits (encodeCNF F) = encodeCNF (splitFormula originalNumber auxNumber 0 F) := by
  simp [splitBits, Machine.run_def, run_formula]

/-- Clause splitting on bit strings is computable in polynomial time by a TM2 machine. -/
theorem isPolyTime_splitBits : Computability.IsPolyTime splitBits := splitter.isPolyTime_run

end TauCeti.Propositional.ThreeCNF
