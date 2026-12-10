/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.Scan

/-!
# Emitting data from a preserved stack

Scan a stack to produce output chunks, keeping its letters on a temporary stack. The final
transfer restores the stack, allowing a counter or index to be written repeatedly.
-/

public section

open Function Turing.TM2

variable {K σ Λ : Type} {Γ : K → Type} [DecidableEq K]

/-- A pushed word is stored in reverse order at the top of the stack. -/
theorem Turing.TM2.stepAux_foldr_push (k : K) (as : List (Γ k))
    (q : Stmt Γ Λ σ) (s : σ) (S : ∀ k, List (Γ k)) :
    stepAux (as.foldr (fun a p => .push k (fun _ => a) p) q) s S =
      stepAux q s (update S k (as.reverse ++ S k)) := by
  induction as generalizing S with
  | nil => simp [update_eq_self]
  | cons a as ih =>
    simp [ih, List.reverse_cons, List.append_assoc]

namespace TauCeti.Computability.Program

private def emitLetter (tmp out : K) (chunk : Bool → List Bool) (b : Bool) :
    Stmt (fun _ : K => Bool) Unit (σ × Option Bool) :=
  .push tmp (fun _ => b) ((chunk b).foldr (fun a q => .push out (fun _ => a) q) .halt)

private def emitStep (tmp out : K) (chunk : Bool → List Bool) :
    Stmt (fun _ : K => Bool) Unit (σ × Option Bool) :=
  .branch (fun s => s.2.getD false) (emitLetter tmp out chunk true)
    (emitLetter tmp out chunk false)

/-- Scatter one fixed output chunk per source bit, accumulating the output in reverse.
The source, temporary, and output addresses must be pairwise distinct. When the temporary
stack is initially empty, the program restores the source and empties the temporary stack. -/
def emit (src tmp out : K) (chunk : Bool → List Bool) :
    Program (fun _ : K => Bool) (σ × Option Bool) :=
  .seq (scan src (fun s b => (s.1, b)) (fun s => s.2.isSome)
    (.instruction (emitStep tmp out chunk))) (transfer tmp src false)

private theorem foldl_emit (chunk : Bool → List Bool) (xs saved written : List Bool) :
    xs.foldl (fun (p : List Bool × List Bool) b => (b :: p.1, (chunk b).reverse ++ p.2))
      (saved, written) = (xs.reverse ++ saved, (xs.flatMap chunk).reverse ++ written) := by
  induction xs generalizing saved written with
  | nil => rfl
  | cons b xs ih => simp [ih, List.reverse_cons, List.reverse_append, List.append_assoc]

/-- Emitting and restoring a stack takes linearly many TM2 steps in its length. -/
theorem eval_emit {src tmp out : K} (hst : src ≠ tmp) (hso : src ≠ out) (hto : tmp ≠ out)
    (chunk : Bool → List Bool) (v : σ) (r : Option Bool) (S : K → List Bool)
    (hempty : S tmp = []) :
    ∃ n ≤ 6 * (S src).length + 4,
      Eval (emit src tmp out chunk) ((v, r), S) n
        ((v, none), update S out (((S src).flatMap chunk).reverse ++ S out)) := by
  let pack (xs saved written : List Bool) := update (update (update S src xs) tmp saved) out written
  have hsrc_update (xs ys zs x) : update (pack xs ys zs) src x = pack x ys zs := by
    unfold pack
    rw [update_comm hso.symm, update_comm hst.symm, update_idem]
  have htmp_update (xs ys zs y) : update (pack xs ys zs) tmp y = pack xs y zs := by
    unfold pack
    rw [update_comm hto.symm, update_idem]
  have hout_update (xs ys zs z) : update (pack xs ys zs) out z = pack xs ys z := by
    simp only [pack, update_idem]
  have hout (xs ys zs : List Bool) : pack xs ys zs out = zs := by
    simp only [pack, update_self]
  have htmp (xs ys zs : List Bool) : pack xs ys zs tmp = ys := by
    simp only [pack, update_of_ne hto, update_self]
  have hstartPack : pack (S src) [] (S out) = S := by
    simp only [pack, update_eq_self, ← hempty]
  let R : List Bool × List Bool → List Bool → Store (fun _ : K => Bool) (σ × Option Bool) → Prop :=
    fun p xs s => ∃ r, s = ((v, r), pack xs p.1 p.2)
  have hsrc (p xs s) (hs : R p xs s) : s.2 src = xs := by
    obtain ⟨r, rfl⟩ := hs
    simp only [pack, update_of_ne hso, update_of_ne hst, update_self]
  have hbody (p b xs s) (hs : R p (b :: xs) s) :
      ∃ n ≤ 1, ∃ t, R (b :: p.1, (chunk b).reverse ++ p.2) xs t ∧
        Eval (.instruction (emitStep tmp out chunk))
          ((s.1.1, some b), update s.2 src xs) n t := by
    obtain ⟨r, rfl⟩ := hs
    refine ⟨1, le_rfl, ((v, some b), pack xs (b :: p.1) ((chunk b).reverse ++ p.2)),
      ⟨some b, rfl⟩, ?_⟩
    have h := Eval.instruction (emitStep tmp out chunk) ((v, some b), pack xs p.1 p.2)
    cases b <;> simpa only [Stmt.execute_def, emitStep, emitLetter, stepAux, Bool.cond_true,
      Bool.cond_false, Option.getD_some, hsrc_update, htmp_update,
      stepAux_foldr_push, htmp, hout_update, hout] using h
  have hstart : R ([], S out) (S src) ((v, r), S) := ⟨r, by rw [hstartPack]⟩
  obtain ⟨n, hn, s, hs, hr⟩ := eval_scan (Γ := fun _ : K => Bool) (σ := σ × Option Bool) src
    (fun s b => (s.1, b)) (fun s => s.2.isSome)
    (.instruction (emitStep tmp out chunk)) _ 1 R (fun _ _ _ _ => rfl) hsrc hbody hstart
  rw [foldl_emit, List.append_nil] at hs
  obtain ⟨r', rfl⟩ := hs
  let y := ((S src).flatMap chunk).reverse ++ S out
  obtain ⟨m, hm, hr'⟩ := eval_transfer (src := tmp) (dst := src) hst false v none
    (pack [] (S src).reverse y)
  simp only [htmp, List.length_reverse] at hm
  have hnil : pack [] (S src).reverse y src = [] := by
    simp only [pack, update_of_ne hso, update_of_ne hst, update_self]
  simp only [htmp, hnil, List.reverse_reverse, List.append_nil, htmp_update, hsrc_update] at hr'
  have hpack : pack (S src) [] y = update S out y := by
    simp only [pack, ← hempty, update_eq_self]
  rw [hpack] at hr'
  exact ⟨m + n, by omega, .seq hr hr'⟩

end TauCeti.Computability.Program
