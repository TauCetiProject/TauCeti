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

variable {K σ : Type} [DecidableEq K]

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

/-- Emitting and restoring a stack takes linearly many TM2 steps in its length. -/
theorem eval_emit {src tmp out : K} (hst : src ≠ tmp) (hso : src ≠ out) (hto : tmp ≠ out)
    (chunk : Bool → List Bool) (v : σ) (r : Option Bool) (S : K → List Bool)
    (hempty : S tmp = []) :
    ∃ n ≤ 6 * (S src).length + 4,
      Eval (emit src tmp out chunk) ((v, r), S) n
        ((v, none), update S out (((S src).flatMap chunk).reverse ++ S out)) := by
  let pack (xs saved written : List Bool) := update (update (update S src xs) tmp saved) out written
  have hsrc_update (xs ys zs x) : update (pack xs ys zs) src x = pack x ys zs := by
    simp only [pack, update_comm hso.symm, update_comm hst.symm, update_idem]
  have htmp_update (xs ys zs y) : update (pack xs ys zs) tmp y = pack xs y zs := by
    simp only [pack, update_comm hto.symm, update_idem]
  have hout_update (xs ys zs z) : update (pack xs ys zs) out z = pack xs ys z := by
    simp only [pack, update_idem]
  have hout (xs ys zs : List Bool) : pack xs ys zs out = zs := update_self _ _ _
  have htmp (xs ys zs : List Bool) : pack xs ys zs tmp = ys := by
    simp only [pack, update_of_ne hto, update_self]
  let output (saved : List Bool) := saved.flatMap (List.reverse ∘ chunk) ++ S out
  let R : List Bool → List Bool → Store (fun _ : K => Bool) (σ × Option Bool) → Prop :=
    fun p xs s => ∃ r, s = ((v, r), pack xs p (output p))
  have hsrc (p xs s) (hs : R p xs s) : s.2 src = xs := by
    obtain ⟨r, rfl⟩ := hs
    simp only [pack, update_of_ne hso, update_of_ne hst, update_self]
  have hbody (p b xs s) (hs : R p (b :: xs) s) :
      ∃ n ≤ 1, ∃ t, R (b :: p) xs t ∧
        Eval (.instruction (emitStep tmp out chunk))
          ((s.1.1, some b), update s.2 src xs) n t := by
    obtain ⟨r, rfl⟩ := hs
    refine ⟨1, le_rfl, ((v, some b), pack xs (b :: p) (output (b :: p))),
      ⟨some b, rfl⟩, ?_⟩
    have h := Eval.instruction (emitStep tmp out chunk) ((v, some b), pack xs p (output p))
    cases b <;> simpa only [Stmt.execute_def, emitStep, emitLetter, stepAux, Bool.cond_true,
      Bool.cond_false, Option.getD_some, hsrc_update, htmp_update,
      stepAux_foldr_push, htmp, hout_update, hout, output, List.flatMap_cons, comp_apply,
      List.append_assoc] using h
  have hstart : R [] (S src) ((v, r), S) := by
    have he : S = pack (S src) [] (S out) := by simp only [pack, ← hempty, update_eq_self]
    exact ⟨r, congrArg (fun U => ((v, r), U)) he⟩
  obtain ⟨n, hn, s, hs, hr⟩ := eval_scan (Γ := fun _ : K => Bool) (σ := σ × Option Bool) src
    (fun s b => (s.1, b)) (fun s => s.2.isSome)
    (.instruction (emitStep tmp out chunk)) _ 1 R (fun _ _ _ _ => rfl) hsrc hbody hstart
  simp only [R, List.foldl_flip_cons_eq_append', List.append_nil, output, ← List.reverse_flatMap]
    at hs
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
