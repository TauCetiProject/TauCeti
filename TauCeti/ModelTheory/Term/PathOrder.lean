/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.Rewriting
import Mathlib.Data.DFinsupp.WellFounded
import TauCeti.Data.Finset.Update
import TauCeti.Data.Multiset.DershowitzManna

/-!
# Path orders on first-order terms

A precedence compares function symbols of possibly different arities, with the smaller
symbol first. Both `TauCeti.RpoLT` and `TauCeti.LpoLT` extend the subterm relation and
allow a smaller head symbol when all its arguments lie below the larger term. In the equal-head
rule the recursive path order compares multisets of arguments, whereas the lexicographic
path order compares argument tuples from the left and still requires every argument of
the smaller term to lie below the larger term.

The multiset comparison follows `Multiset.IsDershowitzMannaLT`, with the recursive
relation in place of the strict part of a preorder. Only syntactically equal terms
cancel. In particular, permuting the arguments *inside* a subterm can prevent cancellation.

The precedence can be any relation. In particular, the path orders need not be strict
orders. For instance, a constant comparable to itself gives a term comparable to itself.

## Main results

* `TauCeti.RpoLT.mono` and `TauCeti.LpoLT.mono` preserve comparisons when the precedence grows.
* `TauCeti.RpoLT.subst` and `TauCeti.LpoLT.subst` allow substitutions into terms over
  another variable type. Together with `TauCeti.isMonotoneTermRel_rpoLT` and
  `TauCeti.isMonotoneTermRel_lpoLT`, stability under substitution lets
  `TauCeti.Rewrites.rel` lift a decrease on rules to a decrease on rewrite steps.
* `TauCeti.RpoLT.varFinset_subset` and `TauCeti.LpoLT.varFinset_subset` put each variable
  of the smaller term in the larger one. Nothing lies below a variable. By the subterm
  rules a variable lies below every term that properly contains it
  (`TauCeti.var_rpoLT_iff`, `TauCeti.var_lpoLT_iff`).
* `TauCeti.wellFounded_rpoLT` and `TauCeti.wellFounded_lpoLT`: for a well-founded precedence
  both path orders are well-founded, over any signature and any type of variables.
  Consequently a set of rules, finite or not, terminates when each of its rules decreases in
  one of them (`TauCeti.wellFounded_rewrites_of_rpoLT`, `TauCeti.wellFounded_rewrites_of_lpoLT`).

## Implementation notes

Neither path order is shown to be transitive here, and the precedence is not extended to a
well-order, so the classical proofs through Kruskal's tree theorem do not apply. Instead
`TauCeti.acc_rpoLT_func` and `TauCeti.acc_lpoLT_func` show directly that a term is accessible
when its head symbol is accessible for the precedence and its arguments are accessible for the
path order. The proof is by induction on the head symbol, then on the arguments: their multiset,
for the Dershowitz–Manna extension `Multiset.DershowitzManna` of the recursive path order
(accessible by `Multiset.acc_dershowitzManna`), or their tuple, ordered lexicographically from
the left (`Pi.Lex.wellFounded`, applied to the accessible terms). Each term below the given one
is then handled by induction on the comparison. Induction on terms gives well-foundedness.

## References

* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of
  some results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199–260,
  footnote 6 to Definition 11.21 and Definition 11.26, clause (i'); Theorems 11.22 and 11.27
  for well-foundedness, and Lemma 11.10 for termination.
* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987),
  69–116, Definition 19. Definition 18 permits permutation within subterms. Theorems 23 and
  24 state the well-foundedness of the path orders.
* N. Dershowitz, *Orderings for term-rewriting systems* (1982), and S. Kamin and J.-J. Lévy,
  *Two generalizations of the recursive path ordering* (1980), for the origins of the
  path orders, as cited by the surveys above.
-/

public section

namespace TauCeti

open FirstOrder Language Term Finset

variable {L : Language} {α β : Type*}

/-- The recursive path order with syntactic cancellation in the multiset comparison.
`RpoLT prec s t` means that `s` lies below `t`. -/
inductive RpoLT (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) :
    L.Term α → L.Term α → Prop
  /-- Every argument lies below its parent. -/
  | arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
      RpoLT prec (ts i) (func f ts)
  /-- A term below an argument lies below its parent. -/
  | of_arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {s : L.Term α} :
      RpoLT prec s (ts i) → RpoLT prec s (func f ts)
  /-- Decrease the head and keep every new argument below the original term. -/
  | of_prec {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
      {ss : Fin m → L.Term α} {ts : Fin n → L.Term α} :
      prec ⟨m, g⟩ ⟨n, f⟩ → (∀ j, RpoLT prec (ss j) (func f ts)) →
      RpoLT prec (func g ss) (func f ts)
  /-- Keep the head and replace a nonempty multiset `X` by `Y`. Each new argument
  lies below a chosen member of `X`, possibly the same one for several arguments. -/
  | multiset {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term α}
      {X Y Z : Multiset (L.Term α)} (hx : X ≠ 0)
      (hs : univ.val.map ss = Z + Y) (ht : univ.val.map ts = Z + X)
      (c : ∀ y ∈ Y, {x // x ∈ X}) (h : ∀ y hy, RpoLT prec y (c y hy).val) :
      RpoLT prec (func f ss) (func f ts)

/-- The lexicographic path order, comparing arguments from left to right.
`LpoLT prec s t` means that `s` lies below `t`. -/
inductive LpoLT (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) :
    L.Term α → L.Term α → Prop
  /-- Every argument lies below its parent. -/
  | arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
      LpoLT prec (ts i) (func f ts)
  /-- A term below an argument lies below its parent. -/
  | of_arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {s : L.Term α} :
      LpoLT prec s (ts i) → LpoLT prec s (func f ts)
  /-- Decrease the head and keep every new argument below the original term. -/
  | of_prec {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
      {ss : Fin m → L.Term α} {ts : Fin n → L.Term α} :
      prec ⟨m, g⟩ ⟨n, f⟩ → (∀ j, LpoLT prec (ss j) (func f ts)) →
      LpoLT prec (func g ss) (func f ts)
  /-- Keep the head, decrease at index `i` after an equal prefix, and keep every
  new argument below the original term. -/
  | lex {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term α} (i : Fin n) :
      (∀ k < i, ss k = ts k) → LpoLT prec (ss i) (ts i) →
      (∀ j, LpoLT prec (ss j) (func f ts)) → LpoLT prec (func f ss) (func f ts)

variable {prec prec' : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
  {s t : L.Term α}

/-- The multiset rule in existential form, without specifying a choice function. -/
theorem RpoLT.of_multiset {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term α}
    {X Y Z : Multiset (L.Term α)} (hx : X ≠ 0)
    (hs : univ.val.map ss = Z + Y) (ht : univ.val.map ts = Z + X)
    (h : ∀ y ∈ Y, ∃ x ∈ X, RpoLT prec y x) : RpoLT prec (func f ss) (func f ts) :=
  .multiset hx hs ht (fun y hy => ⟨_, (h y hy).choose_spec.1⟩) fun y hy =>
    (h y hy).choose_spec.2

/-- Enlarging the precedence preserves recursive path comparisons. -/
theorem RpoLT.mono (h : RpoLT prec s t) (hp : Subrelation prec prec') : RpoLT prec' s t := by
  induction h with
  | arg f ts i => exact .arg f ts i
  | of_arg f ts i _ ih => exact .of_arg f ts i ih
  | of_prec h _ ih => exact .of_prec (hp h) ih
  | multiset hx hs ht c _ ih => exact .multiset hx hs ht c ih

/-- Enlarging the precedence preserves lexicographic path comparisons. -/
theorem LpoLT.mono (h : LpoLT prec s t) (hp : Subrelation prec prec') : LpoLT prec' s t := by
  induction h with
  | arg f ts i => exact .arg f ts i
  | of_arg f ts i _ ih => exact .of_arg f ts i ih
  | of_prec h _ ih => exact .of_prec (hp h) ih
  | lex i he _ _ hi ih => exact .lex i he hi ih

/-- The recursive path order has the subterm property. -/
theorem hasSubtermProperty_rpoLT : HasSubtermProperty (RpoLT (α := α) prec) :=
  hasSubtermProperty_iff.mpr fun f ts i => .arg f ts i

/-- The lexicographic path order has the subterm property. -/
theorem hasSubtermProperty_lpoLT : HasSubtermProperty (LpoLT (α := α) prec) :=
  hasSubtermProperty_iff.mpr fun f ts i => .arg f ts i

/-- Decreasing one argument decreases the term in the recursive path order. -/
theorem isMonotoneTermRel_rpoLT : IsMonotoneTermRel (RpoLT (α := α) prec) := by
  rw [isMonotoneTermRel_iff]
  intro _ _ ts i s h
  refine .of_multiset (X := {ts i}) (Y := {s}) (Z := (univ.erase i).val.map ts)
    (by simp) (Finset.val_map_update_of_mem (mem_univ i) ts s) ?_ (by simpa using h)
  simpa only [Function.update_eq_self] using Finset.val_map_update_of_mem (mem_univ i) ts (ts i)

/-- Decreasing one argument decreases the term in the lexicographic path order. -/
theorem isMonotoneTermRel_lpoLT : IsMonotoneTermRel (LpoLT (α := α) prec) := by
  rw [isMonotoneTermRel_iff]
  intro _ f ts i s h
  exact .lex i (fun k hk => Function.update_of_ne hk.ne _ _) (by simpa using h)
    ((Function.forall_update_iff ts (fun _ u => LpoLT prec u (func f ts))).mpr
      ⟨.of_arg f ts i h, fun j _ => .arg f ts j⟩)

/-- Substitution, even into terms over a different variable type, preserves the
recursive path order. -/
theorem RpoLT.subst (h : RpoLT prec s t) (σ : α → L.Term β) :
    RpoLT prec (s.subst σ) (t.subst σ) := by
  induction h <;> simp only [Term.subst] at *
  case arg f ts i => exact .arg f (fun j => (ts j).subst σ) i
  case of_arg f ts i _ _ ih => exact .of_arg f _ i ih
  case of_prec hp _ ih => exact .of_prec hp ih
  case multiset n _ _ _ X Y Z hx hs ht c _ ih =>
    let sub := fun u : L.Term α => u.subst σ
    have map_parts {us : Fin n → L.Term α} {U : Multiset (L.Term α)}
        (hu : univ.val.map us = Z + U) :
        univ.val.map (fun i => sub (us i)) = Z.map sub + U.map sub := by
      simpa only [Multiset.map_map, Multiset.map_add, Function.comp_def] using
        congrArg (Multiset.map sub) hu
    refine .of_multiset (X := X.map sub) (Y := Y.map sub) (Z := Z.map sub)
      (mt Multiset.map_eq_zero.mp hx) (map_parts hs) (map_parts ht) ?_
    -- After substitution two arguments can coincide. Either preimage supplies a witness.
    rw [Multiset.forall_mem_map_iff]
    intro y hy
    exact ⟨_, Multiset.mem_map_of_mem sub (c y hy).property, ih y hy⟩

/-- Substitution, even into terms over a different variable type, preserves the
lexicographic path order. -/
theorem LpoLT.subst (h : LpoLT prec s t) (σ : α → L.Term β) :
    LpoLT prec (s.subst σ) (t.subst σ) := by
  induction h <;> simp only [Term.subst] at *
  case arg f ts i => exact .arg f (fun j => (ts j).subst σ) i
  case of_arg f ts i _ _ ih => exact .of_arg f _ i ih
  case of_prec hp _ ih => exact .of_prec hp ih
  case lex i he _ _ hi ih => exact .lex i (fun k hk => congrArg (·.subst σ) (he k hk)) hi ih

/-- The recursive path order is stable under substitution. -/
theorem isStableTermRel_rpoLT : IsStableTermRel (RpoLT (α := α) prec) :=
  isStableTermRel_iff.mpr fun _ _ σ h => h.subst σ

/-- The lexicographic path order is stable under substitution. -/
theorem isStableTermRel_lpoLT : IsStableTermRel (LpoLT (α := α) prec) :=
  isStableTermRel_iff.mpr fun _ _ σ h => h.subst σ

/-- Nothing lies below a variable in the recursive path order. -/
@[simp] theorem not_rpoLT_var {x : α} : ¬ RpoLT prec s (var x) := by
  intro h
  cases h

/-- Nothing lies below a variable in the lexicographic path order. -/
@[simp] theorem not_lpoLT_var {x : α} : ¬ LpoLT prec s (var x) := by
  intro h
  cases h

section DecidableEq

variable [DecidableEq α]

/-- Every variable of the smaller term occurs in the larger one in the recursive path order. -/
theorem RpoLT.varFinset_subset (h : RpoLT prec s t) : s.varFinset ⊆ t.varFinset := by
  induction h with
  | arg f ts i => exact hasSubtermProperty_varFinset_subset.rel_func f ts i
  | of_arg f ts i _ ih => exact ih.trans (hasSubtermProperty_varFinset_subset.rel_func f ts i)
  | of_prec _ _ ih =>
    simpa only [Term.varFinset, biUnion_subset, mem_univ, forall_const] using ih
  | @multiset _ f ss ts X Y Z _ hs ht c _ ih =>
    have harg : ∀ u ∈ Z + X, u.varFinset ⊆ (func f ts).varFinset := by
      rw [← ht, Multiset.forall_mem_map_iff]
      exact fun i _ => hasSubtermProperty_varFinset_subset.rel_func f ts i
    rw [Term.varFinset, biUnion_subset]
    intro j _
    have hj : ss j ∈ Z + Y := by
      rw [← hs]
      exact Multiset.mem_map_of_mem ss (by simp)
    rcases Multiset.mem_add.mp hj with hz | hy
    · exact harg _ (Multiset.mem_add.mpr (.inl hz))
    · exact (ih _ hy).trans (harg _ (Multiset.mem_add.mpr (.inr (c _ hy).property)))

/-- Every variable of the smaller term occurs in the larger one in the lexicographic
path order. -/
theorem LpoLT.varFinset_subset (h : LpoLT prec s t) : s.varFinset ⊆ t.varFinset := by
  induction h with
  | arg f ts i => exact hasSubtermProperty_varFinset_subset.rel_func f ts i
  | of_arg f ts i _ ih => exact ih.trans (hasSubtermProperty_varFinset_subset.rel_func f ts i)
  | of_prec _ _ ih | lex _ _ _ _ _ ih =>
    simpa only [Term.varFinset, biUnion_subset, mem_univ, forall_const] using ih

/-- A variable lies below exactly its proper superterms in the recursive path order. -/
@[simp] theorem var_rpoLT_iff {x : α} :
    RpoLT prec (var x) t ↔ x ∈ t.varFinset ∧ var x ≠ t :=
  rel_var_iff_mem_varFinset_and_ne (fun f ts i he => he.symm ▸ RpoLT.arg f ts i)
    (fun f ts i => .of_arg f ts i) RpoLT.varFinset_subset not_rpoLT_var

/-- A variable lies below exactly its proper superterms in the lexicographic path order. -/
@[simp] theorem var_lpoLT_iff {x : α} :
    LpoLT prec (var x) t ↔ x ∈ t.varFinset ∧ var x ≠ t :=
  rel_var_iff_mem_varFinset_and_ne (fun f ts i he => he.symm ▸ LpoLT.arg f ts i)
    (fun f ts i => .of_arg f ts i) LpoLT.varFinset_subset not_lpoLT_var

end DecidableEq

/-! ### Well-foundedness and termination -/

/-- The head-symbol induction behind `TauCeti.acc_rpoLT_func`, with the symbol bundled with its
arity. -/
private theorem acc_rpoLT_func_aux {p : Σ n, L.Functions n} (hp : Acc prec p) :
    ∀ ts : Fin p.1 → L.Term α, (∀ i, Acc (RpoLT prec) (ts i)) →
      Acc (RpoLT prec) (func p.2 ts) := by
  induction hp with
  | intro p _ ihp =>
  obtain ⟨n, f⟩ := p
  -- Inner induction on the multiset of arguments, for the Dershowitz–Manna extension.
  suffices ∀ N, Acc (Multiset.DershowitzManna (RpoLT prec)) N →
      ∀ ts : Fin n → L.Term α, univ.val.map ts = N → (∀ i, Acc (RpoLT prec) (ts i)) →
        Acc (RpoLT prec) (func f ts) from fun ts hts =>
    this _ (Multiset.acc_dershowitzManna (Multiset.forall_mem_map_iff.2 fun i _ => hts i))
      ts rfl hts
  intro N hN
  induction hN with
  | intro N _ ihN =>
  rintro ts rfl hts
  refine ⟨_, fun u hu => ?_⟩
  -- A term below `func f ts` is accessible, by induction on the comparison.
  generalize hT : func f ts = T at hu
  induction hu with
  | arg _ _ i => cases hT; exact hts i
  | of_arg _ _ i h _ => cases hT; exact (hts i).inv h
  | of_prec hg _ ih => cases hT; exact ihp _ hg _ fun j => ih j rfl
  | @multiset _ _ ss _ X Y Z hx hs ht c h _ =>
    cases hT
    have hZX : ∀ x ∈ Z + X, Acc (RpoLT prec) x :=
      ht ▸ Multiset.forall_mem_map_iff.2 fun i _ => hts i
    refine ihN _ (Multiset.dershowitzManna_iff.2
      ⟨Z, Y, X, hx, hs, ht, fun y hy => ⟨_, (c y hy).property, h y hy⟩⟩) ss rfl fun j => ?_
    have hj : ss j ∈ Z + Y := hs ▸ Multiset.mem_map_of_mem ss (mem_univ j)
    rcases Multiset.mem_add.1 hj with hz | hy
    · exact hZX _ (Multiset.mem_add.2 (.inl hz))
    · exact (hZX _ (Multiset.mem_add.2 (.inr (c _ hy).property))).inv (h _ hy)

/-- A term whose head symbol is accessible for the precedence and whose arguments are
accessible for the recursive path order is accessible for the recursive path order. -/
theorem acc_rpoLT_func {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α}
    (hf : Acc prec ⟨n, f⟩) (hts : ∀ i, Acc (RpoLT prec) (ts i)) :
    Acc (RpoLT prec) (func f ts) :=
  acc_rpoLT_func_aux hf ts hts

/-- The head-symbol induction behind `TauCeti.acc_lpoLT_func`, with the symbol bundled with its
arity. -/
private theorem acc_lpoLT_func_aux {p : Σ n, L.Functions n} (hp : Acc prec p) :
    ∀ ts : Fin p.1 → L.Term α, (∀ i, Acc (LpoLT prec) (ts i)) →
      Acc (LpoLT prec) (func p.2 ts) := by
  induction hp with
  | intro p _ ihp =>
  obtain ⟨n, f⟩ := p
  -- Inner induction on the tuple of arguments, compared lexicographically among the
  -- accessible terms.
  let W := {t : L.Term α // Acc (LpoLT prec) t}
  have hW : ∀ _ : Fin n, WellFounded fun a b : W => LpoLT prec a.val b.val :=
    fun _ => ⟨fun a => InvImage.accessible Subtype.val a.property⟩
  suffices ∀ w : Fin n → W, Acc (LpoLT prec) (func f fun i => (w i).val) from
    fun ts hts => this fun i => ⟨ts i, hts i⟩
  intro w
  induction w using (Pi.Lex.wellFounded (· < ·) (hs := hW)).induction with
  | h w ihw =>
  refine ⟨_, fun u hu => ?_⟩
  -- A term below `func f fun i => (w i).val` is accessible, by induction on the comparison.
  generalize hT : (func f fun i => (w i).val) = T at hu
  induction hu with
  | arg _ _ i => cases hT; exact (w i).property
  | of_arg _ _ i h _ => cases hT; exact (w i).property.inv h
  | of_prec hg _ ih => cases hT; exact ihp _ hg _ fun j => ih j rfl
  | @lex _ _ ss _ i he hi _ _ ih =>
    cases hT
    exact ihw (fun j => ⟨ss j, ih j rfl⟩) ⟨i, fun k hk => Subtype.ext (he k hk), hi⟩

/-- A term whose head symbol is accessible for the precedence and whose arguments are
accessible for the lexicographic path order is accessible for the lexicographic path order. -/
theorem acc_lpoLT_func {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α}
    (hf : Acc prec ⟨n, f⟩) (hts : ∀ i, Acc (LpoLT prec) (ts i)) :
    Acc (LpoLT prec) (func f ts) :=
  acc_lpoLT_func_aux hf ts hts

/-- The recursive path order of a well-founded precedence is well-founded, for any signature
and any type of variables. -/
theorem wellFounded_rpoLT (hprec : WellFounded prec) : WellFounded (RpoLT (α := α) prec) := by
  refine ⟨fun t => ?_⟩
  induction t with
  | var x => exact ⟨_, fun _ h => absurd h not_rpoLT_var⟩
  | func f ts ih => exact acc_rpoLT_func (hprec.apply _) ih

/-- The lexicographic path order of a well-founded precedence is well-founded, for any
signature and any type of variables. -/
theorem wellFounded_lpoLT (hprec : WellFounded prec) : WellFounded (LpoLT (α := α) prec) := by
  refine ⟨fun t => ?_⟩
  induction t with
  | var x => exact ⟨_, fun _ h => absurd h not_lpoLT_var⟩
  | func f ts ih => exact acc_lpoLT_func (hprec.apply _) ih

/-- A set of rules terminates if the right side of each rule lies below its left side in the
recursive path order of a well-founded precedence. The set of rules may be infinite. -/
theorem wellFounded_rewrites_of_rpoLT {R : L.Term α → L.Term α → Prop}
    (hprec : WellFounded prec) (hR : ∀ l r, R l r → RpoLT prec r l) :
    WellFounded (flip (Rewrites R)) :=
  wellFounded_rewrites_of_wellFounded (wellFounded_rpoLT hprec)
    isMonotoneTermRel_rpoLT isStableTermRel_rpoLT hR

/-- A set of rules terminates if the right side of each rule lies below its left side in the
lexicographic path order of a well-founded precedence. The set of rules may be infinite. -/
theorem wellFounded_rewrites_of_lpoLT {R : L.Term α → L.Term α → Prop}
    (hprec : WellFounded prec) (hR : ∀ l r, R l r → LpoLT prec r l) :
    WellFounded (flip (Rewrites R)) :=
  wellFounded_rewrites_of_wellFounded (wellFounded_lpoLT hprec)
    isMonotoneTermRel_lpoLT isStableTermRel_lpoLT hR

end TauCeti
