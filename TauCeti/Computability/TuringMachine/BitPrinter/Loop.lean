/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.BitPrinter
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

open Function Polynomial Turing.TM2

/-- The extra arguments supplied to each iteration. -/
inductive LoopArg
  | bit
  | index
  | rest
  deriving DecidableEq, Fintype

/-- The current bit, the unary index, and the unread suffix. -/
@[expose]
def loopArgs (i : ℕ) (b : Bool) (bs : List Bool) : LoopArg → List Bool
  | .bit => [b]
  | .index => List.replicate i true
  | .rest => bs

/-- Concatenate the chunks produced at consecutive indices of the source word. -/
@[expose]
def concatIndexed (f : ℕ → Bool → List Bool → List Bool) (i : ℕ) : List Bool → List Bool
  | [] => []
  | b :: bs => f i b bs ++ concatIndexed f (i + 1) bs

private theorem foldSuffix_concatIndexed (f : ℕ → Bool → List Bool → List Bool)
    (i : ℕ) (xs out : List Bool) :
    Program.foldSuffix (fun (p : ℕ × List Bool) b bs =>
      (p.1 + 1, (f p.1 b bs).reverse ++ p.2)) (i, out) xs =
        (i + xs.length, (concatIndexed f i xs).reverse ++ out) := by
  induction xs generalizing i out with
  | nil => simp [concatIndexed]
  | cons b bs ih =>
    simp only [Program.foldSuffix_cons, ih, concatIndexed, List.reverse_append, List.append_assoc,
      List.length_cons]
    congr 1
    omega

private theorem length_concatIndexed_le (f : ℕ → Bool → List Bool → List Bool)
    (i : ℕ) (xs : List Bool) (n c : ℕ) (hxs : i + xs.length ≤ n)
    (h : ∀ j b ys, j + 1 + ys.length ≤ n → (f j b ys).length ≤ c) :
    (concatIndexed f i xs).length ≤ xs.length * c := by
  induction xs generalizing i with
  | nil => simp [concatIndexed]
  | cons b bs ih =>
    have hb := h i b bs (by simp only [List.length_cons] at hxs; omega)
    have ht := ih (i + 1) (by simp only [List.length_cons] at hxs; omega)
    simp only [concatIndexed, List.length_append, List.length_cons, Nat.succ_mul]
    omega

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
    (xs bits : List Bool) (i : ℕ) (out : List Bool) (a : Option LoopArg) (data : List Bool) :
    update (frame l S xs bits i out) (addresses l a) data =
      extend (addresses l) (update (contents xs bits i out) a data) S :=
  ((addresses l).injective.extend_update _ _ _ _).symm

private theorem frame_set_bit (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .bit) ys = frame l S xs ys i out := by
  change update _ (addresses l (some .bit)) _ = _
  rw [frame_set]
  congr 1
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_rest (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .rest) ys = frame l S ys bits i out := by
  change update _ (addresses l (some .rest)) _ = _
  rw [frame_set]
  congr 1
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_index (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits : List Bool) (i j : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) (slot l .index) (List.replicate j true) =
      frame l S xs bits j out := by
  change update _ (addresses l (some .index)) _ = _
  rw [frame_set]
  congr 1
  funext a
  rcases a with _ | (_ | _ | _) <;> rfl

private theorem frame_set_out (l : LoopLayout V W K) (S : K → List Bool)
    (xs bits ys : List Bool) (i : ℕ) (out : List Bool) :
    update (frame l S xs bits i out) l.out ys = frame l S xs bits i ys := by
  change update _ (addresses l none) _ = _
  rw [frame_set]
  congr 1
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
  simpa only [addBit, Program.execute, stepAux, Option.getD_some, hbit, frame_set_bit] using
    Program.Eval.instruction (.push (slot l .bit) (fun s : Unit × Option Bool => s.2.getD false)
      .halt) (((), some b), frame l S xs [] i out)

private theorem eval_nextIndex (l : LoopLayout V W K) (S : K → List Bool) (xs : List Bool)
    (i : ℕ) (out : List Bool) (b : Bool) (r : Option Bool) :
    Program.Eval (nextIndex l) (((), r), frame l S xs [b] i out) 1
      (((), r), frame l S xs [] (i + 1) out) := by
  have hb : frame l S xs [b] i out (slot l .bit) = [b] := frame_at l S xs [b] i out (some .bit)
  have hi : frame l S xs [] i out (slot l .index) = List.replicate i true :=
    frame_at l S xs [] i out (some .index)
  simpa only [nextIndex, Program.execute, stepAux, hb, hi, List.tail_cons, frame_set_bit,
    ← List.replicate_succ, frame_set_index] using
    Program.Eval.instruction (.pop (slot l .bit) (fun s _ => s)
      (.push (slot l .index) (fun _ => true) .halt)) (((), r), frame l S xs [b] i out)

private def bodyLayout (l : LoopLayout V W K) : Layout (LoopArg ⊕ V) W K :=
  l.withExtraArgs Sum.inl Function.Embedding.inr (fun _ _ => Sum.inl_ne_inr)

omit [DecidableEq K] in
private theorem frame_bodyArgs (l : LoopLayout V W K) (S : K → List Bool) (xs : List Bool)
    (i : ℕ) (out : List Bool) (b : Bool) :
    frame l S xs [b] i out ∘ (bodyLayout l).arg =
      Sum.elim (loopArgs i b xs) (S ∘ l.arg) := by
  funext v
  rcases v with (_ | _ | _) | v
  · exact frame_at l S xs [b] i out (some .bit)
  · exact frame_at l S xs [b] i out (some .index)
  · exact frame_at l S xs [b] i out (some .rest)
  · exact frame_arg l S xs [b] i out v

private def loopBody (l : LoopLayout V W K) (c : Code K) : Code K :=
  .seq (addBit l) (.seq c (nextIndex l))

private theorem realize_body_frame (l : LoopLayout V W K)
    (S : K → List Bool) (n : ℕ) (hn : ∀ v, (S (l.arg v)).length ≤ n)
    (hw : ∀ w, S (l.work (.inr w)) = []) {c : Code K}
    {f : (LoopArg ⊕ V → List Bool) → List Bool} {q : Polynomial ℕ}
    (hc : Realizes (bodyLayout l) c f q) (i : ℕ) (xs : List Bool)
    (b : Bool) (out : List Bool) (r : Option Bool) (hbound : i + xs.length ≤ n) :
    let y := f (Sum.elim (loopArgs i b xs) (S ∘ l.arg))
    y.length ≤ q.eval (n + 1) ∧ ∃ steps ≤ q.eval (n + 1), ∃ r',
      Program.Eval c (((), r), frame l S xs [b] i out) steps
        (((), r'), frame l S xs [b] i (y.reverse ++ out)) := by
  let A := frame l S xs [b] i out
  have hargs : A ∘ (bodyLayout l).arg = Sum.elim (loopArgs i b xs) (S ∘ l.arg) :=
    frame_bodyArgs l S xs i out b
  have hlength (v : LoopArg ⊕ V) : (A ((bodyLayout l).arg v)).length ≤ n + 1 := by
    change ((A ∘ (bodyLayout l).arg) v).length ≤ n + 1
    rw [hargs]
    rcases v with (_ | _ | _) | v
    · exact Nat.succ_pos n
    · simp only [Sum.elim_inl, loopArgs, List.length_replicate]
      omega
    · simp only [Sum.elim_inl, loopArgs]
      omega
    · exact (hn v).trans (Nat.le_succ n)
  have hwork (w : W) : A ((bodyLayout l).work w) = [] :=
    (frame_work l S xs [b] i out w).trans (hw w)
  obtain ⟨hlen, t, ht, r', he⟩ := hc A r (n + 1) hlength hwork
  have hout : A (bodyLayout l).out = out := frame_at l S xs [b] i out none
  refine ⟨by simpa only [hargs] using hlen, t, ht, r', ?_⟩
  have hslot : (bodyLayout l).out = l.out := rfl
  rw [hargs, hout, hslot] at he
  simpa only [A, frame_set_out] using he

private theorem eval_loopBody (l : LoopLayout V W K)
    (S : K → List Bool) (n : ℕ) (hn : ∀ v, (S (l.arg v)).length ≤ n)
    (hw : ∀ w, S (l.work (.inr w)) = []) {c : Code K}
    {f : (LoopArg ⊕ V → List Bool) → List Bool} {q : Polynomial ℕ}
    (hc : Realizes (bodyLayout l) c f q) (i : ℕ) (xs : List Bool)
    (b : Bool) (out : List Bool) (hbound : i + xs.length ≤ n) :
    ∃ steps ≤ q.eval (n + 1) + 2, ∃ r, Program.Eval (loopBody l c)
      (((), some b), frame l S xs [] i out) steps
      (((), r), frame l S xs [] (i + 1)
        ((f (Sum.elim (loopArgs i b xs) (S ∘ l.arg))).reverse ++ out)) := by
  obtain ⟨_, t, ht, r, he⟩ := realize_body_frame l S n hn hw hc i xs b out (some b) hbound
  exact ⟨1 + t + 1, by omega, r, .seq (eval_addBit l S xs i out b)
    (.seq he (eval_nextIndex l S xs i _ b r))⟩

private def scanLoop (l : LoopLayout V W K) (c : Code K) : Code K :=
  Program.scan (slot l .rest) (fun _ b => ((), b)) (fun s => s.2.isSome) (loopBody l c)

private theorem eval_scanLoop (l : LoopLayout V W K) (S : K → List Bool)
    (n : ℕ) (hn : ∀ v, (S (l.arg v)).length ≤ n) (hw : ∀ w, S (l.work (.inr w)) = [])
    {c : Code K} {f : (LoopArg ⊕ V → List Bool) → List Bool} {q : Polynomial ℕ}
    (hc : Realizes (bodyLayout l) c f q) (xs : List Bool) (hxs : xs.length ≤ n) :
    ∃ t ≤ (q.eval (n + 1) + 4) * xs.length + 2,
      Program.Eval (scanLoop l c) (((), none), frame l S xs [] 0 (S l.out)) t
        (((), none), frame l S [] [] xs.length
          ((concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))) 0 xs).reverse
            ++ S l.out)) := by
  let F i b bs := f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))
  let R (p : ℕ × List Bool) bs (s : Program.Store (fun _ : K => Bool) (Unit × Option Bool)) :=
    p.1 + bs.length ≤ n ∧ ∃ r, s = (((), r), frame l S bs [] p.1 p.2)
  have hsrc (p bs s) (h : R p bs s) : s.2 (slot l .rest) = bs := by
    obtain ⟨r, rfl⟩ := h.2
    exact frame_at l S bs [] p.1 p.2 (some .rest)
  have hbody (p b bs s) (h : R p (b :: bs) s) :
      ∃ t ≤ q.eval (n + 1) + 2, ∃ u, R (p.1 + 1, (F p.1 b bs).reverse ++ p.2) bs u ∧
        Program.Eval (loopBody l c) (((), some b), update s.2 (slot l .rest) bs) t u := by
    have h₀ := h.1
    have h₁ : p.1 + 1 + bs.length ≤ n := by simp only [List.length_cons] at h₀; omega
    obtain ⟨r, rfl⟩ := h.2
    obtain ⟨t, ht, r', he⟩ := eval_loopBody l S n hn hw hc p.1 bs b p.2 (by omega)
    exact ⟨t, ht, _, ⟨h₁, r', rfl⟩, by simpa only [frame_set_rest] using he⟩
  have hstart : R (0, S l.out) xs (((), none), frame l S xs [] 0 (S l.out)) :=
    ⟨by simpa using hxs, none, rfl⟩
  obtain ⟨t, ht, u, hu, he⟩ := Program.eval_scan_suffix
    (Γ := fun _ : K => Bool) (σ := Unit × Option Bool)
    (slot l .rest) (fun _ b => ((), b)) (fun s => s.2.isSome) (fun _ _ => rfl)
    (loopBody l c) (fun p b bs => (p.1 + 1, (F p.1 b bs).reverse ++ p.2))
    (q.eval (n + 1) + 2) R hsrc hbody hstart
  rw [foldSuffix_concatIndexed, Nat.zero_add] at hu
  obtain ⟨-, r, rfl⟩ := hu
  exact ⟨t, by simpa only [Nat.add_assoc] using ht, he⟩

private def copySource (l : LoopLayout V W K) (v : V) : Code K :=
  .seq (Program.emit (l.arg v) (slot l .bit) (slot l .index) fun b => [b])
    (Program.drain (slot l .index) (some (slot l .rest)) false)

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
  obtain ⟨m, hm, hmove⟩ := Program.eval_drain_some hab false () none A
  have ha : update A a [] = S := by
    dsimp only [A]
    rw [update_idem, update_eq_self_iff]
    exact (hw .index).symm
  have h₂ : Program.Eval (Program.drain a (some b) false) (((), none), A) m
      (((), none), update S b xs) := by
    rw [ha] at hmove
    simpa only [A, update_self, List.reverse_reverse, update_of_ne hab, b, hw .rest,
      List.append_nil] using hmove
  have hm' : m ≤ 3 * xs.length + 2 := by
    simpa only [A, update_self, List.length_reverse] using hm
  have hB : update S b xs = frame l S xs [] 0 (S l.out) := by
    calc
      _ = update (frame l S [] [] 0 (S l.out)) b xs :=
        congrArg (fun T => update T b xs) (frame_init l S hw).symm
      _ = _ := frame_set_rest l S [] [] xs 0 (S l.out)
  exact ⟨m + n, by dsimp only [xs] at hm'; omega, .seq h₁ (hB ▸ h₂)⟩

private theorem eval_finishLoop (l : LoopLayout V W K) (S : K → List Bool)
    (hw : ∀ a, S (slot l a) = []) (i : ℕ) (out : List Bool) :
    ∃ t ≤ 3 * i + 2, Program.Eval (Program.drain (slot l .index) none false)
      (((), none), frame l S [] [] i out) t (((), none), update S l.out out) := by
  obtain ⟨t, ht, he⟩ := Program.eval_drain_none (slot l .index) false () none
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
  obtain ⟨W, hW, q, hf⟩ := hf
  let p := (q.comp (X + 1) + 4) * X + 12 * X + 10
  refine ⟨LoopArg ⊕ W, inferInstance, p, fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := hf K (bodyLayout l)
  refine ⟨.seq (copySource l v) (.seq (scanLoop l c) (Program.drain (slot l .index) none false)),
    fun S r n hn hw => ?_⟩
  let xs := S (l.arg v)
  let y := concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) (S ∘ l.arg))) 0 xs
  obtain ⟨j, hj, hc'⟩ := eval_copySource l v S r (fun a => hw (.inl a))
  obtain ⟨k, hk, hs⟩ := eval_scanLoop l S n hn (fun w => hw (.inr w)) hc xs (hn v)
  obtain ⟨m, hm, he⟩ := eval_finishLoop l S (fun a => hw (.inl a)) xs.length (y.reverse ++ S l.out)
  have hy : y.length ≤ xs.length * q.eval (n + 1) :=
    length_concatIndexed_le _ 0 xs n _ (by simpa only [Nat.zero_add, xs] using hn v)
      fun i b bs hi =>
        (realize_body_frame l S n hn (fun w => hw (.inr w)) hc i bs b [] none (by omega)).1
  have hlen : xs.length ≤ n := hn v
  have hpol := Nat.mul_le_mul_left (q.eval (n + 1) + 4) hlen
  have hpol' := Nat.mul_le_mul_right (q.eval (n + 1)) hlen
  have hp : p.eval n = (q.eval (n + 1) + 4) * n + 12 * n + 10 := by simp [p]
  have hsteps : m + k + j ≤ p.eval n := by
    rw [hp]
    have hj' : j ≤ 9 * xs.length + 6 := hj
    omega
  refine ⟨hy.trans (hpol'.trans ?_), m + k + j, hsteps, none, .seq hc' (.seq hs he)⟩
  rw [hp, Nat.mul_comm n, Nat.add_mul]
  omega

end TauCeti.BitPrinter
