/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.PathOrder
import TauCeti.ModelTheory.Syntax
import TauCeti.ModelTheory.Term.Associativity

/-!
# Examples of recursive and lexicographic path orders

Small terms distinguish multiset comparison from lexicographic comparison and show
why the choice of precedence matters. In particular, `TauCeti.rpoLT_distrib` orients
distribution when the binary symbol precedes the unary one. Allowing a different
path order for each rule can admit a two-step cycle.

`TauCeti.wellFounded_rewrites_ackermannRule` and `TauCeti.wellFounded_rewrites_freeGroupRule`
prove termination by choosing a single lexicographic path order for each system.
The nested comparison in the third Ackermann rule illustrates the difference between
the orders (`TauCeti.lpoLT_nested` and `TauCeti.not_rpoLT_nested`). If successor precedes
Ackermann and none of Ackermann, successor and zero precedes itself,
`TauCeti.AckermannRule.rpoLT_iff` shows that the recursive path order orients just the
zero rule on variable patterns.

## References

* N. Dershowitz, *Termination of rewriting* (1987), System (20), for Ackermann's function.
* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀?* (1991),
  Example 11.28, for the free group example.
* D. E. Knuth and P. B. Bendix, *Simple word problems in universal algebras* (1970),
  for the group rewriting system.
-/

public section

namespace TauCeti

open FirstOrder Language Term

variable {L : Language} {α : Type*} {f : L.Functions 2} {g : L.Functions 1}
  {a : L.Constants} {x y : α}
  {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}

example [IsEmpty α] [IsEmpty L.Constants] :
    WellFounded (RpoLT (α := α) prec) ∧ WellFounded (LpoLT (α := α) prec) :=
  ⟨wellFounded_of_isEmpty _, wellFounded_of_isEmpty _⟩

-- In the precedence and argument clauses, `apply₁` and `apply₂` supply the tuples
-- `![s]` and `![s, t]` to `func`. The finite quantifiers below range over those tuples.
/-- A unary symbol above a binary symbol distributes over it in the decreasing
direction of the recursive path order. -/
theorem rpoLT_distrib (h : prec ⟨2, f⟩ ⟨1, g⟩) {s t : L.Term α} :
    RpoLT prec (f.apply₂ (g.apply₁ s) (g.apply₁ t)) (g.apply₁ (f.apply₂ s t)) :=
  .of_prec h (Fin.forall_fin_two.mpr
    ⟨isMonotoneTermRel_rpoLT.apply₁ g (hasSubtermProperty_rpoLT.apply₂_left f),
      isMonotoneTermRel_rpoLT.apply₁ g (hasSubtermProperty_rpoLT.apply₂_right f)⟩)

example :
    WellFounded (flip (Rewrites fun l r : L.Term α =>
      ∃ s t, l = g.apply₁ (f.apply₂ s t) ∧ r = f.apply₂ (g.apply₁ s) (g.apply₁ t))) := by
  apply wellFounded_rewrites_of_rpoLT (measure (fun p : Σ n, L.Functions n => 2 - p.1)).wf
  rintro _ _ ⟨s, t, rfl, rfl⟩
  exact rpoLT_distrib (by simp [WellFoundedRelation.rel, InvImage])

/-- Distribution on variables fails to decrease in the recursive path order if
the binary symbol precedes neither itself nor the unary symbol. -/
theorem not_rpoLT_distrib (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩) (hg : ¬ prec ⟨2, f⟩ ⟨1, g⟩) :
    ¬ RpoLT prec (f.apply₂ (g.apply₁ (var x)) (g.apply₁ (var y)))
      (g.apply₁ (f.apply₂ (var x) (var y))) := by
  intro h
  rcases Fin.exists_fin_one.mp ((rpoLT_func_func_iff_of_not_prec (by simp) hg).mp h) with he | hi
  · simp [Functions.apply₂, Functions.apply₁, funext_iff] at he
  · exact hf (hi.prec_of_forall_eq_var (Fin.forall_fin_two.mpr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩))

/-- For any precedence, `f(s, f(g(s), t))` lies below `f(g(s), g(t))` in the
lexicographic path order. This is the comparison in the third Ackermann rule. -/
theorem lpoLT_nested {s t : L.Term α} :
    LpoLT prec (f.apply₂ s (f.apply₂ (g.apply₁ s) t)) (f.apply₂ (g.apply₁ s) (g.apply₁ t)) :=
  .apply₂_of_left (hasSubtermProperty_lpoLT.apply₁ g)
    (isMonotoneTermRel_lpoLT.apply₂_right f _ (hasSubtermProperty_lpoLT.apply₁ g))

/-- For variables `x` and `y`, `f(x, f(g(x), y))` does not lie below `f(g(x), g(y))`
in the recursive path order if `f` does not precede itself and a precedence edge
from `f` to `g` would preclude a loop at `g`. -/
theorem not_rpoLT_nested (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩)
    (hg : ¬ (prec ⟨2, f⟩ ⟨1, g⟩ ∧ prec ⟨1, g⟩ ⟨1, g⟩)) :
    ¬ RpoLT prec (f.apply₂ (var x) (f.apply₂ (g.apply₁ (var x)) (var y)))
      (f.apply₂ (g.apply₁ (var x)) (g.apply₁ (var y))) := by
  intro h
  -- The inner application would need both a smaller head and g(x) below g(z).
  let u := f.apply₂ (g.apply₁ (var x)) (var y)
  have hinner (z : α) : ¬ (u = g.apply₁ (var z) ∨ RpoLT prec u (g.apply₁ (var z))) := by
    rintro (he | hi)
    · unfold u at he
      cases he
    have hz : ∀ j, ∃ a, (![var z] : Fin 1 → L.Term α) j = var a :=
      Fin.forall_fin_one.mpr ⟨z, rfl⟩
    by_cases hp : prec ⟨2, f⟩ ⟨1, g⟩
    · exact hg ⟨hp, (hi.arg_left 0).prec_of_forall_eq_var hz⟩
    · exact hp (hi.prec_of_forall_eq_var hz)
  rcases Fin.exists_fin_two.mp (h.exists_eq_or_rpoLT_arg_of_not_prec hf 1) with hx | hy
  · exact hinner x hx
  · exact hinner y hy

-- The recursive case follows from the swap lemma on accessible arguments.
example (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩) :
    ¬ LpoLT prec (f.apply₂ (var x) (var y)) (f.apply₂ (var y) (var x)) := by
  intro h
  exact hf (h.prec_of_forall_eq_var (Fin.forall_fin_two.mpr ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩))

example (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩) (hg : ¬ prec ⟨2, f⟩ ⟨1, g⟩) (hxy : x ≠ y) :
    ¬ RpoLT prec (f.apply₂ (var x) (var y)) (g.apply₁ (f.apply₂ (var y) (var x))) := by
  intro h
  rcases Fin.exists_fin_one.mp ((rpoLT_func_func_iff_of_not_prec (by simp) hg).mp h) with he | hi
  · simp [Functions.apply₂, funext_iff, hxy] at he
  · exact not_rpoLT_apply₂_swap hf acc_rpoLT_var acc_rpoLT_var hi

example (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩) (h : prec ⟨0, a⟩ ⟨1, g⟩)
    (hg : Acc (RpoLT prec) (g.apply₁ (var x))) :
    let s := f.apply₂ a.term (g.apply₁ (var x))
    let t := f.apply₂ (g.apply₁ (var x)) a.term
    LpoLT prec s t ∧ ¬ RpoLT prec s t ∧ ¬ RpoLT prec t s := by
  have ha : Acc (RpoLT prec) (a.term : L.Term α) := hg.inv (.const_of_prec h)
  exact ⟨.apply₂_of_left (.const_of_prec h) (hasSubtermProperty_lpoLT.apply₂_left f),
    not_rpoLT_apply₂_swap hf ha hg, not_rpoLT_apply₂_swap hf hg ha⟩

-- A missing edge in the precedence can make both path orders intransitive.
example [Nonempty α] (haf : prec ⟨0, a⟩ ⟨2, f⟩) (hfg : prec ⟨2, f⟩ ⟨1, g⟩)
    (hag : ¬ prec ⟨0, a⟩ ⟨1, g⟩) :
    ¬ IsTrans (L.Term α) (RpoLT prec) ∧ ¬ IsTrans (L.Term α) (LpoLT prec) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  constructor <;> intro ht <;>
    exact hag ((ht.trans a.term (f.apply₂ (var x) (var x)) (g.apply₁ (var x))
      (.const_of_prec haf) (.of_prec hfg (Fin.forall_fin_two.mpr
        ⟨.arg g ![var x] 0, .arg g ![var x] 0⟩))).prec_of_forall_eq_var
          (Fin.forall_fin_one.mpr ⟨x, rfl⟩))

-- The two orders can orient opposite directions of the same rule.
example (h : prec ⟨1, g⟩ ⟨2, f⟩) (u : L.Term α) :
    let s := f.apply₂ (g.apply₁ u) u
    let t := f.apply₂ u (g.apply₁ (g.apply₁ u))
    LpoLT prec t s ∧ RpoLT prec s t ∧
      ¬ WellFounded (flip (Rewrites fun l r => l = s ∧ r = t ∨ l = t ∧ r = s)) := by
  intro s t
  refine ⟨.apply₂_of_left (hasSubtermProperty_lpoLT.apply₁ g) (.of_prec h
    (Fin.forall_fin_one.mpr (hasSubtermProperty_lpoLT.apply₂_left f))), ?_, ?_⟩
  · unfold s t Functions.apply₂
    refine .of_multiset (Z := {u}) (Y := {g.apply₁ u}) (X := {g.apply₁ (g.apply₁ u)})
      (by simp) ?_ ?_ ?_
    · simpa [List.ofFn_succ, ← Multiset.cons_coe] using Multiset.pair_comm (g.apply₁ u) u
    · simp [List.ofFn_succ, ← Multiset.cons_coe]
    · simpa using (hasSubtermProperty_rpoLT (prec := prec)).apply₁ g (t := g.apply₁ u)
  · intro hw
    obtain ⟨_, _, hw', _, _, hr⟩ := (wellFounded_rewrites_iff _).mp hw
    exact hw'.asymm.asymm _ _ (hr s t (.inl ⟨rfl, rfl⟩)) (hr t s (.inr ⟨rfl, rfl⟩))

/-! ### Ackermann's function -/

/-- The three defining rules of Ackermann's function with arguments `s` and `t`. -/
inductive AckermannRule (A : L.Functions 2) (S : L.Functions 1) (o : L.Constants)
    (s t : L.Term α) : L.Term α → L.Term α → Prop
  | zero : AckermannRule A S o s t (A.apply₂ o.term t) (S.apply₁ t)
  | succ_zero : AckermannRule A S o s t (A.apply₂ (S.apply₁ s) o.term)
      (A.apply₂ s (S.apply₁ o.term))
  | succ_succ : AckermannRule A S o s t (A.apply₂ (S.apply₁ s) (S.apply₁ t))
      (A.apply₂ s (A.apply₂ (S.apply₁ s) t))

variable {A : L.Functions 2} {S : L.Functions 1} {o : L.Constants} {s t l r : L.Term α}

/-- Each Ackermann rule decreases lexicographically when successor precedes Ackermann. -/
theorem AckermannRule.lpoLT (h : AckermannRule A S o s t l r) (hp : prec ⟨1, S⟩ ⟨2, A⟩) :
    LpoLT prec r l := by
  have hS (u v : L.Term α) : LpoLT prec (S.apply₁ v) (A.apply₂ u v) :=
    .of_prec hp (Fin.forall_fin_one.mpr (hasSubtermProperty_lpoLT.apply₂_right A))
  cases h with
  | zero => exact hS _ _
  | succ_zero => exact .apply₂_of_left (hasSubtermProperty_lpoLT.apply₁ S) (hS _ _)
  | succ_succ => exact lpoLT_nested

/-- Rewriting by all term instances of the three Ackermann rules terminates,
even when the variable type is empty. -/
theorem wellFounded_rewrites_ackermannRule :
    WellFounded (flip (Rewrites fun l r : L.Term α => ∃ s t, AckermannRule A S o s t l r)) :=
  wellFounded_rewrites_of_lpoLT (measure (fun p : Σ n, L.Functions n => p.1)).wf
    fun _ _ ⟨_, _, h⟩ => h.lpoLT (by simp [WellFoundedRelation.rel, InvImage])

/-- If successor precedes Ackermann and none of Ackermann, successor and zero precedes
itself, the recursive path order orients exactly the zero rule on variable patterns. -/
theorem AckermannRule.rpoLT_iff (hA : ¬ prec ⟨2, A⟩ ⟨2, A⟩) (hS : ¬ prec ⟨1, S⟩ ⟨1, S⟩)
    (ho : ¬ prec ⟨0, o⟩ ⟨0, o⟩) (hp : prec ⟨1, S⟩ ⟨2, A⟩)
    (h : AckermannRule A S o (var x) (var y) l r) :
    RpoLT prec r l ↔ l = A.apply₂ o.term (var y) ∧ r = S.apply₁ (var y) := by
  constructor
  · intro hr
    cases h with
    | zero => exact ⟨rfl, rfl⟩
    | succ_zero =>
      -- S(0) cannot decrease S(x), and S(0) below 0 would put 0 below itself.
      exfalso
      rcases Fin.exists_fin_two.mp (hr.exists_eq_or_rpoLT_arg_of_not_prec hA 1) with hx | hz
      · have hne : S.apply₁ o.term ≠ S.apply₁ (var x) := by
          simp [Functions.apply₁, Constants.term, funext_iff]
        exact hS ((hx.resolve_left hne).prec_of_forall_eq_var
          (Fin.forall_fin_one.mpr ⟨x, rfl⟩))
      · have hi : RpoLT prec (S.apply₁ (o.term : L.Term α)) o.term :=
          hz.resolve_left (by simp [Constants.term, Functions.apply₁])
        exact ho ((hi.arg_left 0).prec_of_forall_eq_var fun i => i.elim0)
    | succ_succ => exact (not_rpoLT_nested hA (fun h => hS h.2) hr).elim
  · rintro ⟨rfl, rfl⟩
    exact .of_prec hp (Fin.forall_fin_one.mpr (hasSubtermProperty_rpoLT.apply₂_right A))

/-! ### Free groups -/

/-- The ten Knuth–Bendix rules for free groups, with multiplication `m`, inverse `i`
and identity `e`. The arguments may be arbitrary terms. -/
inductive FreeGroupRule (m : L.Functions 2) (i : L.Functions 1) (e : L.Constants) :
    L.Term α → L.Term α → Prop
  | one_mul (x : L.Term α) : FreeGroupRule m i e (m.apply₂ e.term x) x
  | mul_one (x : L.Term α) : FreeGroupRule m i e (m.apply₂ x e.term) x
  | inv_mul_cancel (x : L.Term α) : FreeGroupRule m i e (m.apply₂ (i.apply₁ x) x) e.term
  | mul_inv_cancel (x : L.Term α) : FreeGroupRule m i e (m.apply₂ x (i.apply₁ x)) e.term
  | mul_assoc (x y z : L.Term α) :
      FreeGroupRule m i e (m.apply₂ (m.apply₂ x y) z) (m.apply₂ x (m.apply₂ y z))
  | inv_one : FreeGroupRule m i e (i.apply₁ e.term) e.term
  | inv_inv (x : L.Term α) : FreeGroupRule m i e (i.apply₁ (i.apply₁ x)) x
  | inv_mul_cancel_left (x z : L.Term α) :
      FreeGroupRule m i e (m.apply₂ (i.apply₁ x) (m.apply₂ x z)) z
  | mul_inv_cancel_left (x z : L.Term α) :
      FreeGroupRule m i e (m.apply₂ x (m.apply₂ (i.apply₁ x) z)) z
  | mul_inv_rev (x y : L.Term α) :
      FreeGroupRule m i e (i.apply₁ (m.apply₂ x y)) (m.apply₂ (i.apply₁ y) (i.apply₁ x))

variable {m : L.Functions 2} {i : L.Functions 1} {e : L.Constants}

/-- All ten rules decrease lexicographically if identity precedes multiplication
and multiplication precedes inverse. -/
theorem FreeGroupRule.lpoLT (h : FreeGroupRule m i e l r)
    (he : prec ⟨0, e⟩ ⟨2, m⟩) (hm : prec ⟨2, m⟩ ⟨1, i⟩) : LpoLT prec r l := by
  cases h with
  | one_mul => exact hasSubtermProperty_lpoLT.apply₂_right m
  | mul_one => exact hasSubtermProperty_lpoLT.apply₂_left m
  | inv_mul_cancel | mul_inv_cancel => exact .const_of_prec he
  | mul_assoc => exact lpoLT_assoc
  | inv_one => exact hasSubtermProperty_lpoLT.apply₁ i
  | inv_inv => exact .of_arg _ _ 0 (hasSubtermProperty_lpoLT.apply₁ i)
  | inv_mul_cancel_left | mul_inv_cancel_left =>
    exact .of_arg _ _ 1 (hasSubtermProperty_lpoLT.apply₂_right m)
  | mul_inv_rev =>
    exact .of_prec hm (Fin.forall_fin_two.mpr
      ⟨isMonotoneTermRel_lpoLT.apply₁ i (hasSubtermProperty_lpoLT.apply₂_right m),
        isMonotoneTermRel_lpoLT.apply₁ i (hasSubtermProperty_lpoLT.apply₂_left m)⟩)

/-- Rewriting by the ten free group rules terminates. -/
theorem wellFounded_rewrites_freeGroupRule :
    WellFounded (flip (Rewrites (FreeGroupRule (α := α) m i e))) := by
  apply wellFounded_rewrites_of_lpoLT
    (measure (fun p : Σ n, L.Functions n => if p.1 = 1 then 3 else p.1)).wf
  intro _ _ h
  apply h.lpoLT <;> simp [WellFoundedRelation.rel, InvImage]

end TauCeti
