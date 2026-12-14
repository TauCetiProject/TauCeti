/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.BitPrinter.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# Indexed loops for bit printers

The loop copies the source, then consumes the copy once. Its body can read the current bit,
the index in unary, the unread suffix, and the original arguments. Only the output and the
three loop stacks change across iterations.
-/

public section

namespace TauCeti.BitPrinter

open Function Polynomial Turing.TM2 TauCeti.Computability

/-- The extra arguments supplied to each iteration. -/
inductive LoopArg
  | bit
  | index
  | rest
  deriving DecidableEq, Fintype

/-- The current bit, the unary index, and the unread suffix. -/
def loopArgs (i : ℕ) (b : Bool) (bs : List Bool) : LoopArg → List Bool
  | .bit => [b]
  | .index => List.replicate i true
  | .rest => bs

/-- The bit argument is the singleton word containing the current bit. -/
@[simp] theorem loopArgs_bit (i : ℕ) (b : Bool) (bs : List Bool) :
    loopArgs i b bs .bit = [b] := (rfl)

/-- The index argument is the unary representation of the current position. -/
@[simp] theorem loopArgs_index (i : ℕ) (b : Bool) (bs : List Bool) :
    loopArgs i b bs .index = List.replicate i true := (rfl)

/-- The rest argument contains the bits following the current bit. -/
@[simp] theorem loopArgs_rest (i : ℕ) (b : Bool) (bs : List Bool) :
    loopArgs i b bs .rest = bs := (rfl)

/-- Concatenate the chunks produced at consecutive indices of the source word. -/
def concatIndexed (f : ℕ → Bool → List Bool → List Bool) (i : ℕ) : List Bool → List Bool
  | [] => []
  | b :: bs => f i b bs ++ concatIndexed f (i + 1) bs

/-- An empty source contributes no output. -/
@[simp] theorem concatIndexed_nil (f : ℕ → Bool → List Bool → List Bool) (i : ℕ) :
    concatIndexed f i [] = [] := (rfl)

/-- The first chunk sees the unread suffix, whose first position has index `i + 1`. -/
@[simp] theorem concatIndexed_cons (f : ℕ → Bool → List Bool → List Bool) (i : ℕ) (b : Bool)
    (bs : List Bool) : concatIndexed f i (b :: bs) = f i b bs ++ concatIndexed f (i + 1) bs := (rfl)

/-- A loop body that ignores the unread suffix concatenates one chunk per bit, indexed from `i`. -/
theorem concatIndexed_eq_flatMap_zipIdx (f : ℕ → Bool → List Bool)
    (i : ℕ) (bs : List Bool) :
    concatIndexed (fun j b _ => f j b) i bs = (bs.zipIdx i).flatMap fun p => f p.2 p.1 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [concatIndexed_cons, List.zipIdx_cons, List.flatMap_cons, ih]

variable {V W K : Type}

private abbrev LoopLayout (V W K : Type) := Layout V (LoopArg ⊕ W) K

private abbrev slot (l : LoopLayout V W K) (a : LoopArg) := l.work (.inl a)

private theorem slot_ne (l : LoopLayout V W K) {a b : LoopArg} (h : a ≠ b) :
    slot l a ≠ slot l b := l.work.injective.ne (Sum.inl_injective.ne h)

private def addresses (l : LoopLayout V W K) : Option LoopArg ↪ K where
  toFun := fun a => a.elim l.out (slot l)
  inj' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact ((l.work_ne_out (.inl b)) h.symm).elim
    · exact ((l.work_ne_out (.inl a)) h).elim
    · exact congrArg some (Sum.inl_injective (l.work.injective h))

private def contents (xs bits : List Bool) (i : ℕ) (out : List Bool) :
    Option LoopArg → List Bool
  | none => out
  | some .rest => xs
  | some .bit => bits
  | some .index => List.replicate i true

private noncomputable def frame (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i : ℕ) (out : List Bool) : K → List Bool :=
  extend (addresses l) (contents xs bits i out) S

private theorem frame_at (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i : ℕ) (out : List Bool) (a : Option LoopArg) :
    frame l S xs bits i out (addresses l a) = contents xs bits i out a :=
  (addresses l).injective.extend_apply _ _ a

private theorem frame_arg (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i : ℕ) (out : List Bool) (v : V) :
    frame l S xs bits i out (l.arg v) = S (l.arg v) :=
  extend_apply' _ _ _ (by
    rintro ⟨_ | a, h⟩
    · exact l.arg_ne_out v h.symm
    · exact l.arg_ne_work v (.inl a) h.symm)

private theorem frame_work (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i : ℕ) (out : List Bool) (w : W) :
    frame l S xs bits i out (l.work (.inr w)) = S (l.work (.inr w)) :=
  extend_apply' _ _ _ (by
    rintro ⟨_ | a, h⟩
    · exact l.work_ne_out (.inr w) h.symm
    · exact Sum.inl_ne_inr (l.work.injective h))

variable [DecidableEq K]

private theorem frame_set (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i : ℕ) (out : List Bool) (a : Option LoopArg) (data : List Bool)
    {xs' bits' : List Bool} {i' : ℕ} {out' : List Bool}
    (h : update (contents xs bits i out) a data = contents xs' bits' i' out') :
    update (frame l S xs bits i out) (addresses l a) data = frame l S xs' bits' i' out' :=
  ((addresses l).injective.extend_update _ _ _ _).symm.trans
    (congrArg (fun f => extend (addresses l) f S) h)

private theorem frame_set_bit (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .bit) ys = frame l S xs ys i out := by
  apply frame_set l S xs bits i out (some .bit)
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_rest (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .rest) ys = frame l S ys bits i out := by
  apply frame_set l S xs bits i out (some .rest)
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_index (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i j : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .index) (List.replicate j true) =
      frame l S xs bits j out := by
  apply frame_set l S xs bits i out (some .index)
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_out (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) l.out ys = frame l S xs bits i ys := by
  apply frame_set l S xs bits i out none
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

omit [DecidableEq K] in
private theorem frame_init (l : LoopLayout V W K) (S : K → List Bool)
    (hw : ∀ a, S (slot l a) = []) : frame l S [] [] 0 (S l.out) = S := by
  funext k
  by_cases h : ∃ a, addresses l a = k
  · obtain ⟨a, rfl⟩ := h
    rw [frame_at]
    cases a with
    | none => rfl
    | some a => cases a <;> exact (hw _).symm
  · exact extend_apply' _ _ _ h

private def addBit (l : LoopLayout V W K) : Code K :=
  .instruction (.push (slot l .bit) (fun s => s.2.getD false) .halt)

private def nextIndex (l : LoopLayout V W K) : Code K :=
  .instruction (.pop (slot l .bit) (fun s _ => s)
    (.push (slot l .index) (fun _ => true) .halt))

private theorem eval_addBit (l : LoopLayout V W K) (S : K → List Bool) (xs : List Bool)
    (i : ℕ) (out : List Bool) (b : Bool) :
    Program.Eval (addBit l) (((), some b), frame l S xs [] i out) 1
      (((), some b), frame l S xs [b] i out) := by
  have hbit : frame l S xs [] i out (slot l .bit) = [] := frame_at l S xs [] i out (some .bit)
  simpa only [addBit, Stmt.execute_def, stepAux, Option.getD_some, hbit, frame_set_bit] using
    Program.Eval.instruction (.push (slot l .bit) (fun s : Unit × Option Bool => s.2.getD false)
      .halt) (((), some b), frame l S xs [] i out)

private theorem eval_nextIndex (l : LoopLayout V W K) (S : K → List Bool) (xs : List Bool)
    (i : ℕ) (out : List Bool) (b : Bool) (r : Option Bool) :
    Program.Eval (nextIndex l) (((), r), frame l S xs [b] i out) 1
      (((), r), frame l S xs [] (i + 1) out) := by
  have hb : frame l S xs [b] i out (slot l .bit) = [b] := frame_at l S xs [b] i out (some .bit)
  have hi : frame l S xs [] i out (slot l .index) = List.replicate i true :=
    frame_at l S xs [] i out (some .index)
  simpa only [nextIndex, Stmt.execute_def, stepAux, hb, hi, List.tail_cons, frame_set_bit,
    ← List.replicate_succ, frame_set_index] using
    Program.Eval.instruction (.pop (slot l .bit) (fun s _ => s)
      (.push (slot l .index) (fun _ => true) .halt)) (((), r), frame l S xs [b] i out)

private def bodyLayout (l : LoopLayout V W K) : Layout (LoopArg ⊕ V) W K :=
  l.withExtraArgs Sum.inl Function.Embedding.inr (fun _ _ => by
    rw [Function.Embedding.inr_apply]
    exact Sum.inl_ne_inr)

omit [DecidableEq K] in
private theorem frame_bodyArgs (l : LoopLayout V W K) (S : K → List Bool) (xs : List Bool)
    (i : ℕ) (out : List Bool) (b : Bool) :
    frame l S xs [b] i out ∘ (bodyLayout l).arg =
      Sum.elim (loopArgs i b xs) (S ∘ l.arg) := by
  rw [bodyLayout, Layout.withExtraArgs_arg]
  funext v
  rcases v with (_ | _ | _) | v
  · exact frame_at l S xs [b] i out (some .bit)
  · exact frame_at l S xs [b] i out (some .index)
  · exact frame_at l S xs [b] i out (some .rest)
  · exact frame_arg l S xs [b] i out v

private def loopBody (l : LoopLayout V W K) (c : Code K) : Code K :=
  .seq (addBit l) (.seq c (nextIndex l))

private theorem eval_loopBody (l : LoopLayout V W K)
    (S : K → List Bool) (n : ℕ) (hn : ∀ v, (S (l.arg v)).length ≤ n)
    (hw : ∀ w, S (l.work (.inr w)) = []) {c : Code K}
    {f : (LoopArg ⊕ V → List Bool) → List Bool} {q : Polynomial ℕ}
    (hc : Realizes (bodyLayout l) c f q) (i : ℕ) (xs : List Bool)
    (b : Bool) (out : List Bool) (hbound : i + 1 + xs.length ≤ n) :
    let y := f (Sum.elim (loopArgs i b xs) (S ∘ l.arg))
    y.length ≤ q.eval n ∧ ∃ steps ≤ q.eval n + 2, ∃ r,
      Program.Eval (loopBody l c) (((), some b), frame l S xs [] i out) steps
        (((), r), frame l S xs [] (i + 1) (y.reverse ++ out)) := by
  let A := frame l S xs [b] i out
  have hargs : A ∘ (bodyLayout l).arg = Sum.elim (loopArgs i b xs) (S ∘ l.arg) :=
    frame_bodyArgs l S xs i out b
  have hlength (v : LoopArg ⊕ V) : (A ((bodyLayout l).arg v)).length ≤ n := by
    rw [← comp_apply (f := A) (g := (bodyLayout l).arg), hargs]
    rcases v with (_ | _ | _) | v
    · simp only [Sum.elim_inl, loopArgs_bit, List.length_singleton]
      omega
    · simp only [Sum.elim_inl, loopArgs_index, List.length_replicate]
      omega
    · simp only [Sum.elim_inl, loopArgs_rest]
      omega
    · exact hn v
  have hwork (w : W) : A ((bodyLayout l).work w) = [] := by
    rw [bodyLayout, Layout.withExtraArgs_work]
    exact (frame_work l S xs [b] i out w).trans (hw w)
  obtain ⟨hlen, t, ht, r, he⟩ := realizes_iff.mp hc A (some b) n hlength hwork
  have hout : A l.out = out := frame_at l S xs [b] i out none
  rw [hargs, bodyLayout, Layout.withExtraArgs_out, hout] at he
  simp only [A, frame_set_out] at he
  exact ⟨by simpa only [hargs] using hlen, 1 + t + 1, by omega, r,
    .seq (eval_addBit l S xs i out b) (.seq he (eval_nextIndex l S xs i _ b r))⟩

private def scanLoop (l : LoopLayout V W K) (c : Code K) : Code K :=
  Program.scan (slot l .rest) (fun _ b => ((), b)) (fun s => s.2.isSome) (loopBody l c)

private theorem eval_scanLoop (l : LoopLayout V W K) (S : K → List Bool)
    (n : ℕ) (hn : ∀ v, (S (l.arg v)).length ≤ n) (hw : ∀ w, S (l.work (.inr w)) = [])
    {c : Code K} {f : (LoopArg ⊕ V → List Bool) → List Bool} {q : Polynomial ℕ}
    (hc : Realizes (bodyLayout l) c f q) (xs : List Bool) (hxs : xs.length ≤ n) :
    let y := concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))) 0 xs
    y.length ≤ xs.length * q.eval n ∧ ∃ t ≤ (q.eval n + 4) * xs.length + 2,
      Program.Eval (scanLoop l c) (((), none), frame l S xs [] 0 (S l.out)) t
        (((), none), frame l S [] [] xs.length (y.reverse ++ S l.out)) := by
  let F i b bs := f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))
  let y := concatIndexed F 0 xs
  let final := y.reverse ++ S l.out
  -- Each of the first i chunks adds at most q.eval n bits to the initial output.
  let R (_ : Unit) bs (s : Program.Store (fun _ : K => Bool) (Unit × Option Bool)) :=
    ∃ i out r, i + bs.length = xs.length ∧ (concatIndexed F i bs).reverse ++ out = final ∧
      out.length ≤ (S l.out).length + i * q.eval n ∧ s = (((), r), frame l S bs [] i out)
  have hsrc (a bs s) (h : R a bs s) : s.2 (slot l .rest) = bs := by
    obtain ⟨i, out, r, -, -, -, rfl⟩ := h
    exact frame_at l S bs [] i out (some .rest)
  have hbody (a b bs s) (h : R a (b :: bs) s) :
      ∃ t ≤ q.eval n + 2, ∃ u, R a bs u ∧
        Program.Eval (loopBody l c) (((), some b), update s.2 (slot l .rest) bs) t u := by
    obtain ⟨i, out, r, hi, hout, hlen, rfl⟩ := h
    simp only [List.length_cons] at hi
    obtain ⟨hchunk, t, ht, r', he⟩ := eval_loopBody l S n hn hw hc i bs b out (by omega)
    refine ⟨t, ht, _, ⟨i + 1, (F i b bs).reverse ++ out, r', by omega, ?_, ?_, rfl⟩, ?_⟩
    · simpa only [concatIndexed_cons, List.reverse_append, List.append_assoc] using hout
    · simp only [List.length_append, List.length_reverse, Nat.succ_mul, F]
      omega
    · simpa only [frame_set_rest] using he
  have hstart : R () xs (((), none), frame l S xs [] 0 (S l.out)) :=
    ⟨0, S l.out, none, Nat.zero_add _, rfl, by simp, rfl⟩
  obtain ⟨t, ht, u, hu, he⟩ := Program.eval_scan
    (Γ := fun _ : K => Bool) (σ := Unit × Option Bool)
    (slot l .rest) (fun _ b => ((), b)) (fun s => s.2.isSome)
    (loopBody l c) (fun a _ => a) (q.eval n + 2) R (fun _ _ _ _ => rfl)
    hsrc hbody (a := ()) hstart
  obtain ⟨i, out, r, hi, hout, hlen, rfl⟩ := hu
  simp only [List.length_nil, Nat.add_zero] at hi
  simp only [concatIndexed_nil, List.reverse_nil, List.nil_append] at hout
  subst i out
  simp only [final, List.length_append, List.length_reverse, Nat.add_comm y.length,
    Nat.add_le_add_iff_left] at hlen
  exact ⟨hlen, t, by simpa only [Nat.add_assoc] using ht, he⟩

private def copySource (l : LoopLayout V W K) (v : V) : Code K :=
  .seq (Program.emit (l.arg v) (slot l .bit) (slot l .index) fun b => [b])
    (Program.transfer (slot l .index) (slot l .rest) false)

private theorem eval_copySource (l : LoopLayout V W K) (v : V) (S : K → List Bool)
    (r : Option Bool) (hw : ∀ a, S (slot l a) = []) :
    ∃ t ≤ 9 * (S (l.arg v)).length + 6,
      Program.Eval (copySource l v) (((), r), S) t
        (((), none), frame l S (S (l.arg v)) [] 0 (S l.out)) := by
  let a := slot l .index
  let b := slot l .rest
  let xs := S (l.arg v)
  let A := update S a xs.reverse
  have hab : b ≠ a := slot_ne l (by decide)
  obtain ⟨n, hn, hrun⟩ := Program.eval_emit (l.arg_ne_work v (.inl .bit))
    (l.arg_ne_work v (.inl .index)) (slot_ne l (by decide)) (fun b => [b]) () r S (hw .bit)
  have h₁ : Program.Eval (Program.emit (l.arg v) (slot l .bit) a fun b => [b])
      (((), r), S) n (((), none), A) := by
    simpa only [A, xs, a, List.flatMap_singleton', hw .index, List.append_nil] using hrun
  obtain ⟨m, hm, h₂⟩ :=
    Program.eval_transfer_reversed S hab (hw .index) (hw .rest) () none xs false
  have hB : update S b xs = frame l S xs [] 0 (S l.out) := by
    calc
      _ = update (frame l S [] [] 0 (S l.out)) b xs :=
        congrArg (fun T => update T b xs) (frame_init l S hw).symm
      _ = _ := frame_set_rest l S [] [] xs 0 (S l.out)
  exact ⟨m + n, by dsimp only [xs] at hm; omega, .seq h₁ (hB ▸ h₂)⟩

private theorem eval_finishLoop (l : LoopLayout V W K) (S : K → List Bool)
    (hw : ∀ a, S (slot l a) = []) (i : ℕ) (out : List Bool) :
    ∃ t ≤ 3 * i + 2, Program.Eval (Program.clear (slot l .index))
      (((), none), frame l S [] [] i out) t (((), none), update S l.out out) := by
  obtain ⟨t, ht, he⟩ := Program.eval_clear (slot l .index) () none
    (frame l S [] [] i out)
  have hi : frame l S [] [] i out (slot l .index) = List.replicate i true :=
    frame_at l S [] [] i out (some .index)
  have hframe : update (frame l S [] [] i out) (slot l .index) [] = update S l.out out := by
    calc
      _ = frame l S [] [] 0 out := frame_set_index l S [] [] i 0 out
      _ = update (frame l S [] [] 0 (S l.out)) l.out out :=
        (frame_set_out l S [] [] out 0 (S l.out)).symm
      _ = _ := congrArg (fun T => update T l.out out) (frame_init l S hw)
  exact ⟨t, by simpa only [hi, List.length_replicate] using ht, hframe ▸ he⟩

/-- A bounded loop prints one chunk for each source bit. The body can read that bit, its
unary index, the remaining source, and the original arguments. -/
theorem IsPoly.forEach {f : (LoopArg ⊕ V → List Bool) → List Bool}
    (hf : IsPoly f) (v : V) :
    IsPoly (fun X => concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) X)) 0 (X v)) := by
  obtain ⟨W, hW, q, hf⟩ := isPoly_iff.mp hf
  let p := (q + 4) * X + 12 * X + 10
  refine isPoly_iff.mpr ⟨LoopArg ⊕ W, inferInstance, p, fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := hf K (bodyLayout l)
  refine ⟨.seq (copySource l v) (.seq (scanLoop l c) (Program.clear (slot l .index))),
    realizes_iff.mpr (fun S r n hn hw => ?_)⟩
  let xs := S (l.arg v)
  let y := concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))) 0 xs
  obtain ⟨j, hj, hc'⟩ := eval_copySource l v S r (fun a => hw (.inl a))
  obtain ⟨hy, k, hk, hs⟩ := eval_scanLoop l S n hn (fun w => hw (.inr w)) hc xs (hn v)
  obtain ⟨m, hm, he⟩ := eval_finishLoop l S (fun a => hw (.inl a)) xs.length (y.reverse ++ S l.out)
  have hlen : xs.length ≤ n := hn v
  have hpol := Nat.mul_le_mul_left (q.eval n + 4) hlen
  have hpol' := Nat.mul_le_mul_right (q.eval n) hlen
  have hp : p.eval n = (q.eval n + 4) * n + 12 * n + 10 := by simp [p]
  have hsteps : m + k + j ≤ p.eval n := by
    rw [hp]
    have hj' : j ≤ 9 * xs.length + 6 := hj
    omega
  refine ⟨hy.trans (hpol'.trans ?_), m + k + j, hsteps, none, .seq hc' (.seq hs he)⟩
  rw [hp, Nat.mul_comm n, Nat.add_mul]
  omega

end TauCeti.BitPrinter
