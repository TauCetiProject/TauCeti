/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.PolyTime
public import TauCeti.Computability.TuringMachine.Emit
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Finite.Sum

/-!
# Polynomial-time bit printers

A printer reads its arguments without changing them, uses temporary stacks that it
empties before returning, and adds its output in reverse to a designated stack.
Both its time and the length of the added string are bounded by a polynomial in a
common bound on the lengths of the arguments.
-/

public section

namespace TauCeti.BitPrinter

open Function Polynomial Turing.TM2 TauCeti.Computability

/-- Stack addresses for a printer. Arguments may share a stack. The output and temporary
stacks have distinct addresses disjoint from the arguments. -/
structure Layout (V W K : Type) where
  /-- Address of each argument. -/
  arg : V → K
  /-- Address of the output accumulator. -/
  out : K
  /-- Addresses of the temporary stacks. -/
  work : W ↪ K
  /-- The arguments are disjoint from the output. -/
  arg_ne_out : ∀ v, arg v ≠ out
  /-- Temporary stacks are disjoint from the output. -/
  work_ne_out : ∀ w, work w ≠ out
  /-- The arguments are disjoint from temporary stacks. -/
  arg_ne_work : ∀ v w, arg v ≠ work w

/-- The structured program of a printer uses bit stacks and one buffered bit. -/
abbrev Code (K : Type) := Program (fun _ : K => Bool) (Unit × Option Bool)

/-- A program realizes a printer if it restores the arguments, empties its work stacks,
and writes the result in reverse onto the output stack within the assigned time. -/
def Realizes {V W K : Type} [DecidableEq K] (l : Layout V W K) (c : Code K)
    (f : (V → List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∀ (S : K → List Bool) (r : Option Bool) (n : ℕ),
    (∀ v, (S (l.arg v)).length ≤ n) → (∀ w, S (l.work w) = []) →
      (f (S ∘ l.arg)).length ≤ q.eval n ∧
        ∃ t ≤ q.eval n, ∃ r', Program.Eval c (((), r), S) t
          (((), r'), update S l.out ((f (S ∘ l.arg)).reverse ++ S l.out))

/-- The length bound and the time-bounded execution of a realizing program. -/
theorem realizes_iff {V W K : Type} [DecidableEq K] {l : Layout V W K} {c : Code K}
    {f : (V → List Bool) → List Bool} {q : Polynomial ℕ} :
    Realizes l c f q ↔ ∀ (S : K → List Bool) (r : Option Bool) (n : ℕ),
      (∀ v, (S (l.arg v)).length ≤ n) → (∀ w, S (l.work w) = []) →
        (f (S ∘ l.arg)).length ≤ q.eval n ∧
          ∃ t ≤ q.eval n, ∃ r', Program.Eval c (((), r), S) t
            (((), r'), update S l.out ((f (S ∘ l.arg)).reverse ++ S l.out)) := (Iff.rfl)

/-- A bit printer can be realized in polynomial time for any compatible choice of stack
addresses. -/
def IsPoly {V : Type} (f : (V → List Bool) → List Bool) : Prop :=
  ∃ W : Type, Finite W ∧ ∃ q : Polynomial ℕ,
    ∀ (K : Type) [DecidableEq K] (l : Layout V W K),
      ∃ c : Code K, Realizes l c f q

/-- A printer has a finite workspace and a uniform polynomial bound for every layout. -/
theorem isPoly_iff {V : Type} {f : (V → List Bool) → List Bool} :
    IsPoly f ↔ ∃ W : Type, Finite W ∧ ∃ q : Polynomial ℕ,
      ∀ (K : Type) [DecidableEq K] (l : Layout V W K),
        ∃ c : Code K, Realizes l c f q := (Iff.rfl)

variable {U V W K : Type} [DecidableEq K]

private def Layout.withWork (l : Layout V W K) (e : U ↪ W) : Layout V U K where
  arg := l.arg
  out := l.out
  work := e.trans l.work
  arg_ne_out := l.arg_ne_out
  work_ne_out w := l.work_ne_out (e w)
  arg_ne_work v w := l.arg_ne_work v (e w)

private def Layout.withArgs (l : Layout V W K) (e : U → V) : Layout U W K where
  arg := l.arg ∘ e
  out := l.out
  work := l.work
  arg_ne_out v := l.arg_ne_out (e v)
  work_ne_out := l.work_ne_out
  arg_ne_work v w := l.arg_ne_work (e v) w

/-- A single instruction writes a whole fixed bit string in reverse. -/
def push (out : K) (bits : List Bool) : Code K :=
  .instruction (bits.foldr (fun b q => .push out (fun _ => b) q) .halt)

/-- In one TM2 step, `push` prepends `bits.reverse` to the output and preserves all other stacks. -/
theorem eval_push (out : K) (bits : List Bool) (S : K → List Bool) (r : Option Bool) :
    Program.Eval (push out bits) (((), r), S) 1
      (((), r), update S out (bits.reverse ++ S out)) := by
  simpa only [push, Stmt.execute_def, stepAux_foldr_push, stepAux] using
    Program.Eval.instruction (bits.foldr (fun b q => .push out (fun _ => b) q) .halt) (((), r), S)

/-- A fixed string can be printed. -/
theorem isPoly_const (bits : List Bool) : IsPoly (fun _ : V → List Bool => bits) := by
  refine ⟨Empty, inferInstance, C (bits.length + 1), fun K _ l => ⟨push l.out bits, ?_⟩⟩
  intro S r n _ _
  exact ⟨by simp, 1, by simp, r, eval_push l.out bits S r⟩

/-- Printing a fixed chunk for each bit of an argument is polynomial-time. -/
theorem isPoly_flatMap (v : V) (chunk : Bool → List Bool) :
    IsPoly (fun X => (X v).flatMap chunk) := by
  let b := max (chunk false).length (chunk true).length
  refine ⟨Unit, inferInstance, (C (b + 6)) * X + 4, fun K _ l => ?_⟩
  refine ⟨Program.emit (l.arg v) (l.work ()) l.out chunk, ?_⟩
  intro S r n hn hw
  have hlen := List.sum_le_length_nsmul
    ((S (l.arg v)).map fun o => (chunk o).length) b
    (List.forall_mem_map.mpr fun o _ => by cases o <;> simp [b])
  simp only [List.length_map, nsmul_eq_mul, Nat.cast_id] at hlen
  obtain ⟨k, hk, hrun⟩ := Program.eval_emit (l.arg_ne_work v ()) (l.arg_ne_out v)
    (l.work_ne_out ()) chunk () r S (hw ())
  have hmul := Nat.mul_le_mul_right b (hn v)
  have heval : ((C (b + 6)) * X + 4 : Polynomial ℕ).eval n = (b + 6) * n + 4 := by
    simp
  rw [heval]
  constructor
  · rw [List.length_flatMap]
    exact (hlen.trans hmul).trans (by rw [Nat.add_mul, Nat.mul_comm b n]; omega)
  · exact ⟨k, hk.trans (by rw [Nat.add_mul]; have := hn v; omega), none, hrun⟩

/-- A printer can rename or reuse its arguments. -/
theorem IsPoly.precomp {f : (V → List Bool) → List Bool} (hf : IsPoly f) (e : V → U) :
    IsPoly (fun X => f (X ∘ e)) := by
  obtain ⟨W, hW, q, hf⟩ := hf
  refine ⟨W, hW, q, fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := hf K (l.withArgs e)
  exact ⟨c, fun S r n hn hw => hc S r n (fun v => hn (e v)) hw⟩

/-- The output of two printers can be concatenated. -/
theorem IsPoly.append {f g : (V → List Bool) → List Bool} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun X => f X ++ g X) := by
  obtain ⟨Wf, hWf, p, hf⟩ := hf
  obtain ⟨Wg, hWg, q, hg⟩ := hg
  refine ⟨Wf ⊕ Wg, inferInstance, p + q, fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := hf K (l.withWork (Function.Embedding.inl))
  obtain ⟨d, hd⟩ := hg K (l.withWork (Function.Embedding.inr))
  refine ⟨.seq c d, fun S r n hn hw => ?_⟩
  obtain ⟨hflen, t, ht, r', hc⟩ := hc S r n hn (fun w => hw (.inl w))
  let S' := update S l.out ((f (S ∘ l.arg)).reverse ++ S l.out)
  have he : S' ∘ l.arg = S ∘ l.arg := update_comp_eq_of_forall_ne S _ l.arg_ne_out
  obtain ⟨hglen, u, hu, r'', hd⟩ := hd S' r' n
    (fun v => by
      have hv := congrFun he v
      simp only [comp_apply] at hv
      simpa only [Layout.withWork, hv] using hn v)
    (fun w => by
      simpa only [Layout.withWork, Function.Embedding.trans_apply, Function.Embedding.inr_apply,
        S', update_of_ne (l.work_ne_out _)] using hw (.inr w))
  simp only [Layout.withWork] at hflen
  simp only [Layout.withWork, he] at hglen
  have hrun := Program.Eval.seq hc hd
  rw [Polynomial.eval_add]
  refine ⟨by simp only [List.length_append]; omega, u + t, by omega, r'', ?_⟩
  simpa only [Layout.withWork, S', he, update_self, update_idem, List.reverse_append,
    List.append_assoc] using hrun

private def bufferHead (k : K) : Code K :=
  .instruction (.peek k (fun _ b => ((), b)) .halt)

private theorem eval_bufferHead (k : K) (S : K → List Bool) (r : Option Bool) :
    Program.Eval (bufferHead k) (((), r), S) 1 (((), (S k).head?), S) := by
  simpa only [bufferHead, Stmt.execute_def, stepAux] using
    Program.Eval.instruction (.peek k (fun _ b => ((), b)) .halt) (((), r), S)

/-- A printer can select a branch by testing the first bit of an argument. -/
theorem IsPoly.branch {f g : (V → List Bool) → List Bool}
    (hf : IsPoly f) (hg : IsPoly g) (v : V) (test : Option Bool → Bool) :
    IsPoly (fun X => if test (X v).head? then f X else g X) := by
  obtain ⟨Wf, hWf, p, hf⟩ := hf
  obtain ⟨Wg, hWg, q, hg⟩ := hg
  refine ⟨Wf ⊕ Wg, inferInstance, p + q + 2, fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := hf K (l.withWork Function.Embedding.inl)
  obtain ⟨d, hd⟩ := hg K (l.withWork Function.Embedding.inr)
  refine ⟨.seq (bufferHead (l.arg v)) (.branch (fun s => test s.2) c d), fun S r n hn hw => ?_⟩
  have hread := eval_bufferHead (l.arg v) S r
  simp only [comp_apply, eval_add, eval_ofNat]
  by_cases htest : test (S (l.arg v)).head? = true
  · obtain ⟨hlen, t, ht, r', hrun⟩ := hc S (S (l.arg v)).head? n hn (fun w => hw (.inl w))
    rw [ite_eq_left htest]
    exact ⟨hlen.trans (by omega), t + 1 + 1, by omega, r', .seq hread (.branch_true htest hrun)⟩
  · obtain ⟨hlen, t, ht, r', hrun⟩ := hd S (S (l.arg v)).head? n hn (fun w => hw (.inr w))
    rw [ite_eq_right htest]
    exact ⟨hlen.trans (by omega), t + 1 + 1, by omega, r',
      .seq hread (.branch_false (Bool.eq_false_iff.mpr htest) hrun)⟩

private def Layout.withOutput (l : Layout V W K) (w : W) (e : U ↪ W)
    (h : ∀ u, e u ≠ w) : Layout V U K where
  arg := l.arg
  out := l.work w
  work := e.trans l.work
  arg_ne_out v := l.arg_ne_work v w
  work_ne_out u := l.work.injective.ne (h u)
  arg_ne_work v u := l.arg_ne_work v (e u)

/-- Reuse some temporary stacks as additional read-only arguments of a subprogram. -/
def Layout.withExtraArgs {A : Type} (l : Layout V W K) (extra : A → W) (e : U ↪ W)
    (h : ∀ a u, extra a ≠ e u) : Layout (A ⊕ V) U K where
  arg := Sum.elim (l.work ∘ extra) l.arg
  out := l.out
  work := e.trans l.work
  arg_ne_out := Sum.rec (fun a => l.work_ne_out (extra a)) l.arg_ne_out
  work_ne_out u := l.work_ne_out (e u)
  arg_ne_work := Sum.rec (fun a u => l.work.injective.ne (h a u))
    (fun v u => l.arg_ne_work v (e u))

section

omit [DecidableEq K]

variable {A : Type} (l : Layout V W K) (extra : A → W) (e : U ↪ W) (h : ∀ a u, extra a ≠ e u)

/-- Extra arguments use the selected temporary stacks. Original arguments keep their addresses. -/
@[simp] theorem Layout.withExtraArgs_arg :
    (l.withExtraArgs extra e h).arg = Sum.elim (l.work ∘ extra) l.arg := (rfl)

/-- Adding read-only arguments preserves the output address. -/
@[simp] theorem Layout.withExtraArgs_out : (l.withExtraArgs extra e h).out = l.out := (rfl)

/-- The subprogram uses the temporary stacks selected by `e`. -/
@[simp] theorem Layout.withExtraArgs_work :
    (l.withExtraArgs extra e h).work = e.trans l.work := (rfl)

end

private theorem eval_clearArgument (S : K → List Bool) {b out : K} (hbo : b ≠ out)
    (hb : S b = []) (z bits : List Bool) (s : Option Bool) :
    ∃ k ≤ 3 * z.length + 2,
      Program.Eval (Program.clear b)
        (((), s), update (update S b z) out bits) k (((), none), update S out bits) := by
  let D := update (update S b z) out bits
  obtain ⟨k, hk, hclear⟩ := Program.eval_clear b () s D
  have he : update D b [] = update S out bits := by
    dsimp only [D]
    have hreset : update S b [] = S := update_eq_self_iff.mpr hb.symm
    rw [update_comm hbo.symm, update_idem, hreset]
  exact ⟨k, by simpa only [D, update_of_ne hbo, update_self] using hk,
    by simpa only [he] using hclear⟩

/-- A printer can store the result of another printer and use it as an additional argument. -/
theorem IsPoly.bind {f : (V → List Bool) → List Bool}
    {g : (Unit ⊕ V → List Bool) → List Bool} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun X => g (Sum.elim (fun _ => f X) X)) := by
  obtain ⟨Wf, hWf, p, hf⟩ := hf
  obtain ⟨Wg, hWg, q, hg⟩ := hg
  refine ⟨Bool ⊕ Wf ⊕ Wg, inferInstance, 7 * p + q.comp (X + p) + 4, fun K _ l => ?_⟩
  let a := l.work (.inl false)
  let b := l.work (.inl true)
  let lf := l.withOutput (.inl false) (Function.Embedding.inl.trans Function.Embedding.inr)
    (fun _ => Sum.inr_ne_inl)
  let lg := l.withExtraArgs (fun (_ : Unit) => .inl true)
    (Function.Embedding.inr.trans Function.Embedding.inr) (fun _ _ => Sum.inl_ne_inr)
  obtain ⟨c, hc⟩ := hf K lf
  obtain ⟨d, hd⟩ := hg K lg
  refine ⟨.seq c (.seq (Program.transfer a b false)
    (.seq d (Program.clear b))), fun S r n hn hw => ?_⟩
  let z := f (S ∘ l.arg)
  let A := update S a z.reverse
  let B := update S b z
  obtain ⟨hz, j, hj, s, hrun⟩ := hc S r n hn (fun w => hw (.inr (.inl w)))
  have hzlen : z.length ≤ p.eval n := by
    simpa only [lf, Layout.withOutput, z] using hz
  have ha : S a = [] := hw (.inl false)
  have hb : S b = [] := hw (.inl true)
  have hfirst : Program.Eval c (((), r), S) j (((), s), A) := by
    simpa only [lf, Layout.withOutput, a, ha, List.append_nil, z, A] using hrun
  obtain ⟨k, hk, hsecond⟩ :=
    Program.eval_transfer_reversed S (l.work.injective.ne (by simp)) ha hb () s z false
  have hargs : B ∘ lg.arg = Sum.elim (fun _ => z) (S ∘ l.arg) := by
    funext v
    cases v with
    | inl u => exact update_self ..
    | inr v => exact update_of_ne (l.arg_ne_work v (.inl true)) _ _
  obtain ⟨hlen, j', hj', r', hbody⟩ := hd B none (n + p.eval n)
    (fun v => by
      rw [← comp_apply (f := B) (g := lg.arg), hargs]
      cases v with
      | inl => exact hzlen.trans (Nat.le_add_left _ _)
      | inr v => exact (hn v).trans (Nat.le_add_right _ _))
    (fun w => (update_of_ne (l.work.injective.ne Sum.inr_ne_inl) _ _).trans
      (hw (.inr (.inr w))))
  let y := g (Sum.elim (fun _ => z) (S ∘ l.arg))
  have hbo : b ≠ l.out := l.work_ne_out (.inl true)
  let D := update B l.out (y.reverse ++ S l.out)
  have hthird : Program.Eval d (((), none), B) j' (((), r'), D) := by
    have hout : lg.out = l.out := Layout.withExtraArgs_out ..
    simpa only [hout, hargs, D, y, B, update_of_ne hbo.symm] using hbody
  obtain ⟨k', hk', hlast⟩ := eval_clearArgument S hbo hb z (y.reverse ++ S l.out) r'
  simp only [eval_add, eval_ofNat, eval_mul, eval_comp, eval_X]
  have hylen : y.length ≤ q.eval (n + p.eval n) := by simpa only [hargs, y] using hlen
  exact ⟨hylen.trans (by omega), k' + j' + k + j, by omega, none,
    .seq hfirst (.seq hsecond (.seq hthird hlast))⟩

private def oneArgument (W : Type) : Layout Unit W (Option (Option W)) where
  arg _ := none
  out := some none
  work := ⟨fun w => some (some w), fun _ _ h => Option.some.inj (Option.some.inj h)⟩
  arg_ne_out _ := by simp
  work_ne_out _ := fun h => Option.some_ne_none _ (Option.some.inj h)
  arg_ne_work _ _ := by simp

private theorem eval_finishPrinter {W : Type} [DecidableEq W] (x y : List Bool) (r : Option Bool) :
    let l := oneArgument W
    let S := update (fun _ : Option (Option W) => []) none x
    ∃ n ≤ 3 * x.length + 3 * y.length + 4,
      Program.Eval (.seq (Program.clear (none : Option (Option W)))
        (Program.transfer l.out none false)) (((), r), update S l.out y.reverse) n
        (((), none), update (fun _ => []) none y) := by
  let empty := fun _ : Option (Option W) => ([] : List Bool)
  have hne := (oneArgument W).arg_ne_out ()
  obtain ⟨u, hu, he⟩ := eval_clearArgument empty hne rfl x y.reverse r
  obtain ⟨v, hv, hp⟩ := Program.eval_transfer_reversed empty hne rfl rfl () none y false
  exact ⟨v + u, by omega, .seq he hp⟩

/-- A printer with one argument gives a polynomial-time bit-string function. -/
theorem IsPoly.isPolyTime {f : List Bool → List Bool}
    (hf : IsPoly (fun X : Unit → List Bool => f (X ()))) : Computability.IsPolyTime f := by
  obtain ⟨W, hW, q, hf⟩ := hf
  classical
  let K := Option (Option W)
  let l := oneArgument W
  obtain ⟨c, hc⟩ := hf K l
  let p := 4 * q + 3 * X + 4
  apply Computability.isPolyTime_iff.mpr
  apply Exists.nonempty
  apply Program.exists_tm2ComputableInPolyTime
    (.seq c (.seq (Program.clear (none : K))
      (Program.transfer l.out none false))) none none ((), none) id id f p
  intro x
  let S := update (fun _ : K => []) none x
  have ha (v : Unit) : S (l.arg v) = x := by
    simp only [l, oneArgument, S, update_self]
  have hw (w : W) : S (l.work w) = [] := update_of_ne (by simp [l, oneArgument]) _ _
  obtain ⟨hflen, a, ha', r, he⟩ := hc S none x.length
    (fun v => by rw [ha]) hw
  have hlen : (f x).length ≤ q.eval x.length := by simpa only [comp_apply, ha] using hflen
  obtain ⟨b, hb, hfinish⟩ := eval_finishPrinter (W := W) x (f x) r
  have hrun : Program.Eval c (((), none), S) a (((), r), update S l.out (f x).reverse) := by
    have ho : S l.out = [] := update_of_ne (by simp [l, oneArgument]) _ _
    simpa only [comp_apply, ha, ho, List.append_nil] using he
  have hp : p.eval x.length = 4 * q.eval x.length + 3 * x.length + 4 := by simp [p]
  have htime : b + a ≤ p.eval x.length := by rw [hp]; omega
  exact ⟨b + a, by simpa only [id_eq] using htime, .seq hrun hfinish⟩

end TauCeti.BitPrinter
