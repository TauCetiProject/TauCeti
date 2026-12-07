/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.BitPrinter.Loop

/-!
# Unary counters and ranges for bit printers

The counters are represented in unary. Fixed polynomial expressions in the input length
can be evaluated by nested bounded loops. Other loops can use these counters as bounds.
-/

public section

namespace TauCeti.BitPrinter

open Function Polynomial

variable {A V : Type}

/-- A count is polynomial-time printable if its unary representation is. -/
abbrev IsPolyCount (f : (V → List Bool) → ℕ) : Prop :=
  IsPoly (fun X => List.replicate (f X) true)

/-- A printer can copy an argument. -/
theorem isPoly_arg (a : V) : IsPoly (fun X => X a) := by
  simpa only [List.flatMap_singleton'] using isPoly_flatMap a (fun b => [b])

/-- A printer can concatenate a fixed list of subprograms. -/
theorem IsPoly.flatMap_const (ls : List A) (f : A → (V → List Bool) → List Bool)
    (h : ∀ a ∈ ls, IsPoly (f a)) :
    IsPoly (fun X => ls.flatMap fun a => f a X) := by
  induction ls with
  | nil => exact isPoly_const []
  | cons a ls ih =>
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A bounded loop can consume a word computed by an earlier printer. -/
theorem IsPoly.forWord {x : (V → List Bool) → List Bool}
    {f : (LoopArg ⊕ V → List Bool) → List Bool} (hx : IsPoly x) (hf : IsPoly f) :
    IsPoly (fun X => concatIndexed (fun i b bs => f (Sum.elim (loopArgs i b bs) X)) 0 (x X)) := by
  let rename : LoopArg ⊕ V → LoopArg ⊕ (Unit ⊕ V) :=
    Sum.map id Sum.inr
  have h := (hf.precomp rename).forEach (.inl () : Unit ⊕ V)
  have h' := hx.bind h
  have he (X : V → List Bool) (i : ℕ) (b : Bool) (bs : List Bool) :
      Sum.elim (loopArgs i b bs) (Sum.elim (fun _ : Unit => x X) X) ∘ rename =
        Sum.elim (loopArgs i b bs) X := by
    funext v
    cases v <;> rfl
  simpa only [he, Sum.elim_inl] using h'

/-- Concatenating fixed-size chunks for the bits of an argument counts its length in unary. -/
theorem isPolyCount_length (v : V) : IsPolyCount (fun X => (X v).length) := by
  have h (x : List Bool) : x.flatMap (fun _ => [true]) = List.replicate x.length true := by
    induction x <;> simp [List.replicate_succ, *]
  simpa only [h] using isPoly_flatMap v (fun _ => [true])

theorem isPolyCount_const (n : ℕ) : IsPolyCount (fun _ : V → List Bool => n) :=
  isPoly_const (List.replicate n true)

/-- Rename the arguments of a unary counter. -/
theorem IsPolyCount.precomp {U : Type} {f : (V → List Bool) → ℕ} (hf : IsPolyCount f)
    (e : V → U) : IsPolyCount (fun X => f (X ∘ e)) :=
  IsPoly.precomp hf e

/-- Apply a fixed bit substitution to the word produced by a printer. -/
theorem IsPoly.flatMap {f : (V → List Bool) → List Bool} (hf : IsPoly f)
    (chunk : Bool → List Bool) :
    IsPoly (fun X => (f X).flatMap chunk) :=
  hf.bind (isPoly_flatMap (Sum.inl () : Unit ⊕ V) chunk)

/-- The length of a printable word can be printed in unary. -/
theorem IsPoly.length {f : (V → List Bool) → List Bool} (hf : IsPoly f) :
    IsPolyCount (fun X => (f X).length) :=
  hf.bind (isPolyCount_length (Sum.inl () : Unit ⊕ V))

/-- The sum of two unary counters can be printed. -/
theorem IsPolyCount.add {f g : (V → List Bool) → ℕ} (hf : IsPolyCount f) (hg : IsPolyCount g) :
    IsPolyCount (fun X => f X + g X) := by
  simpa only [IsPolyCount, List.replicate_add] using IsPoly.append hf hg

private theorem concatIndexed_const_mul (n m i : ℕ) :
    concatIndexed (fun _ _ _ => List.replicate m true) i (List.replicate n true) =
      List.replicate (n * m) true := by
  induction n generalizing i with
  | zero => simp [concatIndexed]
  | succ n ih =>
    rw [List.replicate_succ, concatIndexed, ih, Nat.succ_mul, Nat.add_comm, List.replicate_add]

/-- Nesting two bounded loops multiplies unary counters. -/
theorem IsPolyCount.mul {f g : (V → List Bool) → ℕ} (hf : IsPolyCount f) (hg : IsPolyCount g) :
    IsPolyCount (fun X => f X * g X) := by
  simpa only [IsPolyCount, Sum.elim_comp_inr, concatIndexed_const_mul] using
    IsPoly.forWord hf (IsPoly.precomp hg (Sum.inr : V → LoopArg ⊕ V))

private theorem IsPolyCount.pow {f : (V → List Bool) → ℕ} (hf : IsPolyCount f) (n : ℕ) :
    IsPolyCount (fun X => f X ^ n) := by
  induction n with
  | zero => simpa using isPolyCount_const (V := V) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Evaluation of a fixed natural-coefficient polynomial on a unary counter is polynomial-time. -/
theorem IsPolyCount.eval {f : (V → List Bool) → ℕ} (hf : IsPolyCount f) (p : Polynomial ℕ) :
    IsPolyCount (fun X => p.eval (f X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial] using (isPolyCount_const a).mul (hf.pow n)

private theorem concatIndexed_const_pred (n i : ℕ) :
    concatIndexed (fun _ _ bs => if (!bs.head?.isSome) = true then [] else [true])
        i (List.replicate n true) = List.replicate (n - 1) true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, concatIndexed, ih]
    cases n <;> simp [List.replicate_succ]

private theorem IsPolyCount.pred {f : (V → List Bool) → ℕ} (hf : IsPolyCount f) :
    IsPolyCount (fun X => f X - 1) := by
  have h := IsPoly.forWord hf
    ((isPoly_const []).branch (isPoly_const [true]) (.inl LoopArg.rest : LoopArg ⊕ V)
      (fun o => !o.isSome))
  simp only [Sum.elim_inl, loopArgs] at h
  have he : (fun X => concatIndexed (fun _ _ bs => if (!bs.head?.isSome) = true then [] else [true])
      0 (List.replicate (f X) true)) = fun X => List.replicate (f X - 1) true :=
    funext fun X => concatIndexed_const_pred (f X) 0
  change IsPoly (fun X => List.replicate (f X - 1) true)
  rw [← he]
  exact h

/-- A fixed number of unary marks can be removed, stopping at zero. -/
theorem IsPolyCount.subConst {f : (V → List Bool) → ℕ} (hf : IsPolyCount f) (k : ℕ) :
    IsPolyCount (fun X => f X - k) := by
  induction k with
  | zero => simpa only [Nat.sub_zero] using hf
  | succ k ih => simpa only [Nat.sub_sub, Nat.add_one] using ih.pred

/-- A printer can test a unary counter for zero. -/
theorem IsPoly.ifZero {f : (V → List Bool) → ℕ} (hf : IsPolyCount f)
    {p q : (V → List Bool) → List Bool} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun X => if f X = 0 then p X else q X) := by
  have h := IsPoly.bind hf
    ((hp.precomp (Sum.inr : V → Unit ⊕ V)).branch (hq.precomp Sum.inr) (.inl ())
      (fun o => o.isNone))
  have hz (n : ℕ) : (List.replicate n true).head?.isNone = true ↔ n = 0 := by
    cases n <;> simp
  simpa only [Sum.elim_inl, Sum.elim_comp_inr, hz] using h

/-- A printer can test a unary counter against a fixed constant. -/
theorem IsPoly.ifLtConst {f : (V → List Bool) → ℕ} (hf : IsPolyCount f) (k : ℕ)
    {p q : (V → List Bool) → List Bool} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun X => if f X < k then p X else q X) := by
  cases k with
  | zero => simpa only [Nat.not_lt_zero, ↓reduceIte] using hq
  | succ k =>
    have h (n : ℕ) : n - k = 0 ↔ n < k + 1 := by omega
    simpa only [h] using (hf.subConst k).ifZero hp hq

/-- A printer can look up a unary index in a fixed table. -/
theorem IsPoly.lookup {f : (V → List Bool) → ℕ} (hf : IsPolyCount f)
    (ls : List A) (body : Option A → (V → List Bool) → List Bool)
    (hbody : ∀ a, IsPoly (body a)) :
    IsPoly (fun X => body (ls[f X]?) X) := by
  induction ls generalizing f with
  | nil =>
    simpa only [List.getElem?_nil] using hbody none
  | cons a ls ih =>
    have hp := hf.ifZero (hbody (some a)) (ih (hf.subConst 1))
    have he (n : ℕ) : (a :: ls)[n]? = if n = 0 then some a else ls[n - 1]? := by
      cases n <;> simp
    have he' : (fun X => if f X = 0 then body (some a) X else body ls[f X - 1]? X) =
        fun X => body (a :: ls)[f X]? X := by
      funext X
      rw [he]
      split <;> rfl
    exact he' ▸ hp

private theorem concatIndexed_replicate (f : ℕ → ℕ → List Bool) (n i : ℕ) :
    concatIndexed (fun j _ bs => f j bs.length) i (List.replicate n true) =
      (List.range' i n).flatMap fun j => f j (i + n - 1 - j) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change concatIndexed _ i (true :: List.replicate n true) =
      (i :: List.range' (i + 1) n).flatMap _
    rw [concatIndexed, List.flatMap_cons, List.length_replicate, ih]
    have he : i + (n + 1) - 1 - i = n := by omega
    have he' (j : ℕ) : i + 1 + n - 1 - j = i + (n + 1) - 1 - j := by omega
    simp only [he, he']

/-- A range loop supplies both its index and the number of later iterations as unary counters. -/
theorem IsPoly.forRange {count : (V → List Bool) → ℕ} (hc : IsPolyCount count)
    {f : (V → List Bool) → ℕ → ℕ → List Bool}
    (hf : IsPoly (fun X : LoopArg ⊕ V → List Bool =>
      f (X ∘ Sum.inr) (X (.inl .index)).length (X (.inl .rest)).length)) :
    IsPoly (fun X => (List.range (count X)).flatMap fun i => f X i (count X - 1 - i)) := by
  simpa only [IsPolyCount, Sum.elim_comp_inr, Sum.elim_inl, loopArgs, List.length_replicate,
    concatIndexed_replicate, Nat.zero_add, ← List.range_eq_range'] using IsPoly.forWord hc hf

theorem concatIndexed_eq_flatMap_zipIdx (f : ℕ → Bool → List Bool)
    (i : ℕ) (bs : List Bool) :
    concatIndexed (fun j b _ => f j b) i bs = (bs.zipIdx i).flatMap fun p => f p.2 p.1 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [concatIndexed, List.zipIdx_cons, List.flatMap_cons, ih]

/-- An indexed loop can read the bits of a computed word. -/
theorem IsPoly.forBits {x : (V → List Bool) → List Bool} (hx : IsPoly x)
    {f : (V → List Bool) → ℕ → Bool → List Bool}
    (hf : IsPoly (fun X : LoopArg ⊕ V → List Bool =>
      f (X ∘ Sum.inr) (X (.inl .index)).length ((X (.inl .bit)).head?.getD false))) :
    IsPoly (fun X => ((x X).zipIdx).flatMap fun p => f X p.2 p.1) := by
  simpa only [Sum.elim_inl, Sum.elim_comp_inr, loopArgs, List.length_replicate, List.head?_cons,
    Option.getD_some, concatIndexed_eq_flatMap_zipIdx] using IsPoly.forWord hx hf

end TauCeti.BitPrinter
