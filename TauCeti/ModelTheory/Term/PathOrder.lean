/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Multiset.DershowitzManna
public import TauCeti.ModelTheory.Term.Rewriting
import Mathlib.Data.DFinsupp.WellFounded
import TauCeti.Data.Finset.Update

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

* `TauCeti.rpoLT_func_func_iff` and `TauCeti.lpoLT_func_func_iff` characterize comparisons
  of applications. Between distinct heads without a precedence edge only comparison with an
  argument remains (`TauCeti.rpoLT_func_func_iff_of_not_prec`,
  `TauCeti.lpoLT_func_func_iff_of_not_prec`).
* `TauCeti.RpoLT.arg_left` and `TauCeti.LpoLT.arg_left` put every argument of a smaller
  application below the larger term.
* `TauCeti.RpoLT.func_cases` gives pointwise consequences of multiset descent.
  Without a precedence edge, each new argument equals or lies below some old argument
  (`TauCeti.RpoLT.exists_eq_or_rpoLT_arg_of_not_prec`).
  If the head does not precede itself, permuting accessible arguments cannot give a
  recursive decrease (`TauCeti.not_rpoLT_func_func_of_map_eq`, `TauCeti.not_rpoLT_apply₂_swap`).
* When every argument of the larger application is a variable, both orders require
  the smaller head to precede the larger one (`TauCeti.RpoLT.prec_of_forall_eq_var`,
  `TauCeti.LpoLT.prec_of_forall_eq_var`).
* `TauCeti.LpoLT.apply₂_of_left` compares binary applications when the first argument
  decreases and the new second argument lies below the original application.
* `TauCeti.RpoLT.mono` and `TauCeti.LpoLT.mono` preserve comparisons when the precedence grows.
* `TauCeti.RpoLT.subst` and `TauCeti.LpoLT.subst` allow substitutions into terms over
  another variable type. Together with `TauCeti.isMonotoneTermRel_rpoLT` and
  `TauCeti.isMonotoneTermRel_lpoLT`, stability under substitution lets
  `TauCeti.Rewrites.rel` lift a decrease on rules to a decrease on rewrite steps.
* `TauCeti.RpoLT.varFinset_subset` and `TauCeti.LpoLT.varFinset_subset` put each variable
  of the smaller term in the larger one. Nothing lies below a variable, so variables are
  accessible (`TauCeti.acc_rpoLT_var`, `TauCeti.acc_lpoLT_var`). By the subterm
  rules a variable lies below every term that properly contains it
  (`TauCeti.var_rpoLT_iff`, `TauCeti.var_lpoLT_iff`).
* `TauCeti.wellFounded_rpoLT` and `TauCeti.wellFounded_lpoLT`: for a well-founded precedence
  both path orders are well-founded, over any signature and any type of variables.
  `TauCeti.not_wellFounded_rpoLT` and `TauCeti.not_wellFounded_lpoLT` give the obstruction
  from a descending sequence of constants.
* A set of rules, finite or not, terminates when all rules decrease in the same path order
  for a well-founded precedence (`TauCeti.wellFounded_rewrites_of_rpoLT`,
  `TauCeti.wellFounded_rewrites_of_lpoLT`).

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

/-- A constant lies below any application with a larger head in the recursive path order. -/
theorem RpoLT.const_of_prec {a : L.Constants} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term α} (h : prec ⟨0, a⟩ ⟨n, f⟩) :
    RpoLT prec a.term (func f ts) := by
  unfold Constants.term
  exact .of_prec h fun i => i.elim0

/-- A constant lies below any application with a larger head in the lexicographic path order. -/
theorem LpoLT.const_of_prec {a : L.Constants} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term α} (h : prec ⟨0, a⟩ ⟨n, f⟩) :
    LpoLT prec a.term (func f ts) := by
  unfold Constants.term
  exact .of_prec h fun i => i.elim0

/-- Two applications compare in the recursive path order exactly by an argument,
a precedence edge with bounds on the new arguments, or a multiset decrease at equal heads. -/
theorem rpoLT_func_func_iff {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α} :
    RpoLT prec (func g ss) (func f ts) ↔
      (∃ j, func g ss = ts j ∨ RpoLT prec (func g ss) (ts j)) ∨
      (prec ⟨m, g⟩ ⟨n, f⟩ ∧ ∀ i, RpoLT prec (ss i) (func f ts)) ∨
      (⟨m, g⟩ : Σ n, L.Functions n) = ⟨n, f⟩ ∧
        Multiset.DershowitzManna (RpoLT prec) (univ.val.map ss) (univ.val.map ts) := by
  constructor
  · intro h
    generalize he : func g ss = u at h
    cases h with
    | arg _ _ j => exact .inl ⟨j, .inl rfl⟩
    | of_arg _ _ j hj => exact .inl ⟨j, .inr hj⟩
    | of_prec hp ha => cases he; exact .inr (.inl ⟨hp, ha⟩)
    | multiset hx hs ht c hr =>
      cases he
      exact .inr (.inr ⟨rfl, Multiset.dershowitzManna_iff.mpr
        ⟨_, _, _, hx, hs, ht, fun y hy => ⟨_, (c y hy).property, hr y hy⟩⟩⟩)
  · rintro (⟨j, he | hj⟩ | ⟨hp, ha⟩ | ⟨he, hm⟩)
    · rw [he]
      exact .arg f ts j
    · exact .of_arg f ts j hj
    · exact .of_prec hp ha
    · cases he
      obtain ⟨_, _, _, hx, hs, ht, hr⟩ := Multiset.dershowitzManna_iff.mp hm
      exact .of_multiset hx hs ht hr

/-- In a recursive path comparison of applications, the smaller term is at or below
an argument, or its head precedes the larger head and all its arguments lie below the
larger term, or the heads agree and each left argument equals or lies below some right
argument. In the last case at least one right argument has a predecessor. -/
theorem RpoLT.func_cases {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (h : RpoLT prec (func g ss) (func f ts)) :
    (∃ j, func g ss = ts j ∨ RpoLT prec (func g ss) (ts j)) ∨
      (prec ⟨m, g⟩ ⟨n, f⟩ ∧ ∀ i, RpoLT prec (ss i) (func f ts)) ∨
      (⟨m, g⟩ : Σ n, L.Functions n) = ⟨n, f⟩ ∧ (∃ j w, RpoLT prec w (ts j)) ∧
        ∀ i, ∃ j, ss i = ts j ∨ RpoLT prec (ss i) (ts j) := by
  rcases rpoLT_func_func_iff.mp h with ha | hp | ⟨he, hm⟩
  · exact .inl ha
  · exact .inr (.inl hp)
  cases he
  refine .inr (.inr ⟨rfl, ?_, fun i => ?_⟩)
  · obtain ⟨Z, Y, X, hY, -, ht, hr⟩ := hm.exists_add_of_card_le (by simp)
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hY
    obtain ⟨x, hx, hxy⟩ := hr y hy
    have hx' : x ∈ Z + X := Multiset.mem_add.mpr (.inr hx)
    rw [← ht] at hx'
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx'
    exact ⟨j, y, hxy⟩
  · simpa using hm.exists_mem_eq_or_rel (Multiset.mem_map_of_mem ss (mem_univ_val i))

/-- Two applications compare in the lexicographic path order exactly by an argument
or by bounding every new argument and decreasing the head or, at equal heads,
the argument tuple in lexicographic order. -/
theorem lpoLT_func_func_iff {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α} :
    LpoLT prec (func g ss) (func f ts) ↔
      (∃ j, func g ss = ts j ∨ LpoLT prec (func g ss) (ts j)) ∨
      (prec ⟨m, g⟩ ⟨n, f⟩ ∧ ∀ i, LpoLT prec (ss i) (func f ts)) ∨
      ∃ he : (⟨m, g⟩ : Σ n, L.Functions n) = ⟨n, f⟩,
        Pi.Lex (· < ·) (LpoLT prec) ss (fun i => ts (i.cast (congrArg Sigma.fst he))) ∧
        ∀ i, LpoLT prec (ss i) (func f ts) := by
  constructor
  · intro h
    generalize he : func g ss = u at h
    cases h with
    | arg _ _ j => exact .inl ⟨j, .inl rfl⟩
    | of_arg _ _ j hj => exact .inl ⟨j, .inr hj⟩
    | of_prec hp ha => cases he; exact .inr (.inl ⟨hp, ha⟩)
    | lex i heq hi ha =>
      cases he
      exact .inr (.inr ⟨rfl, ⟨i, heq, hi⟩, ha⟩)
  · rintro (⟨j, he | hj⟩ | ⟨hp, ha⟩ | ⟨he, ⟨i, heq, hi⟩, ha⟩)
    · rw [he]
      exact .arg f ts j
    · exact .of_arg f ts j hj
    · exact .of_prec hp ha
    · cases he
      exact .lex i heq hi ha

/-- Applications with distinct heads and no precedence edge compare in the recursive path
order only through an argument of the larger one. -/
theorem rpoLT_func_func_iff_of_not_prec {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (hne : (⟨m, g⟩ : Σ n, L.Functions n) ≠ ⟨n, f⟩) (hp : ¬ prec ⟨m, g⟩ ⟨n, f⟩) :
    RpoLT prec (func g ss) (func f ts) ↔
      ∃ j, func g ss = ts j ∨ RpoLT prec (func g ss) (ts j) :=
  rpoLT_func_func_iff.trans
    (or_iff_left (not_or.mpr ⟨fun h => hp h.1, fun h => hne h.1⟩))

/-- Applications with distinct heads and no precedence edge compare in the lexicographic path
order only through an argument of the larger one. -/
theorem lpoLT_func_func_iff_of_not_prec {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (hne : (⟨m, g⟩ : Σ n, L.Functions n) ≠ ⟨n, f⟩) (hp : ¬ prec ⟨m, g⟩ ⟨n, f⟩) :
    LpoLT prec (func g ss) (func f ts) ↔
      ∃ j, func g ss = ts j ∨ LpoLT prec (func g ss) (ts j) :=
  lpoLT_func_func_iff.trans
    (or_iff_left (not_or.mpr ⟨fun h => hp h.1, fun h => hne h.1⟩))

/-- Permuting accessible arguments cannot decrease the recursive path order if the
head does not precede itself. -/
theorem not_rpoLT_func_func_of_map_eq {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term α}
    (hf : ¬ prec ⟨n, f⟩ ⟨n, f⟩) (ha : ∀ i, Acc (RpoLT prec) (ts i))
    (he : univ.val.map ss = univ.val.map ts) :
    ¬ RpoLT prec (func f ss) (func f ts) := by
  have harg (j) : RpoLT prec (ts j) (func f ss) := by
    have hj : ts j ∈ univ.val.map ss := he.symm ▸ Multiset.mem_map_of_mem ts (mem_univ_val j)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hj
    rw [← hi]
    exact .arg f ss i
  intro h
  rcases rpoLT_func_func_iff.mp h with ⟨j, hj | hj⟩ | ⟨hp, _⟩ | ⟨_, hm⟩
  · exact (ha j).not_rel_self (hj ▸ harg j)
  · exact (ha j).transGen.not_rel_self (.tail (.single (harg j)) hj)
  · exact hf hp
  · rw [he] at hm
    exact (Multiset.acc_dershowitzManna
      (Multiset.forall_mem_map_iff.mpr fun i _ => ha i)).not_rel_self hm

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

/-- Variables are accessible for the recursive path order for every precedence. -/
@[simp] theorem acc_rpoLT_var {x : α} : Acc (RpoLT prec) (var x) :=
  ⟨_, fun _ h => (not_rpoLT_var h).elim⟩

/-- Variables are accessible for the lexicographic path order for every precedence. -/
@[simp] theorem acc_lpoLT_var {x : α} : Acc (LpoLT prec) (var x) :=
  ⟨_, fun _ h => (not_lpoLT_var h).elim⟩

/-- Every argument of a smaller application is itself below the larger term in the
recursive path order, even without transitivity of the precedence. -/
theorem RpoLT.arg_left {m : ℕ} {g : L.Functions m} {ss : Fin m → L.Term α}
    (h : RpoLT prec (func g ss) t) (i : Fin m) : RpoLT prec (ss i) t := by
  induction t with
  | var => exact (not_rpoLT_var h).elim
  | func f ts ih =>
    rcases h.func_cases with ⟨j, he | hj⟩ | ⟨_, ha⟩ | ⟨_, _, ha⟩
    · exact .of_arg f ts j (he ▸ RpoLT.arg g ss i)
    · exact .of_arg f ts j (ih j hj)
    · exact ha i
    · obtain ⟨j, he | hj⟩ := ha i
      · rw [he]
        exact .arg f ts j
      · exact .of_arg f ts j hj

/-- Every argument of a smaller application is itself below the larger term in the
lexicographic path order, even without transitivity of the precedence. -/
theorem LpoLT.arg_left {m : ℕ} {g : L.Functions m} {ss : Fin m → L.Term α}
    (h : LpoLT prec (func g ss) t) (i : Fin m) : LpoLT prec (ss i) t := by
  induction t with
  | var => exact (not_lpoLT_var h).elim
  | func f ts ih =>
    rcases lpoLT_func_func_iff.mp h with ⟨j, he | hj⟩ | ⟨_, ha⟩ | ⟨_, _, ha⟩
    · exact .of_arg f ts j (he ▸ LpoLT.arg g ss i)
    · exact .of_arg f ts j (ih j hj)
    · exact ha i
    · exact ha i

/-- Without a precedence edge, each argument of the smaller application must equal
or lie below an argument of the larger one in the recursive path order. -/
theorem RpoLT.exists_eq_or_rpoLT_arg_of_not_prec {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (h : RpoLT prec (func g ss) (func f ts)) (hp : ¬ prec ⟨m, g⟩ ⟨n, f⟩) (i : Fin m) :
    ∃ j, ss i = ts j ∨ RpoLT prec (ss i) (ts j) := by
  rcases h.func_cases with ⟨j, he | hj⟩ | ⟨hprec, _⟩ | ⟨_, _, hall⟩
  · exact ⟨j, .inr (he ▸ RpoLT.arg g ss i)⟩
  · exact ⟨j, .inr (hj.arg_left i)⟩
  · exact (hp hprec).elim
  · exact hall i

/-- Swapping two accessible arguments cannot give a recursive path decrease when
the binary symbol does not precede itself. -/
theorem not_rpoLT_apply₂_swap {f : L.Functions 2} (hf : ¬ prec ⟨2, f⟩ ⟨2, f⟩)
    (hs : Acc (RpoLT prec) s) (ht : Acc (RpoLT prec) t) :
    ¬ RpoLT prec (f.apply₂ s t) (f.apply₂ t s) := by
  unfold Functions.apply₂
  apply not_rpoLT_func_func_of_map_eq hf (Fin.forall_fin_two.mpr ⟨ht, hs⟩)
  simpa [List.ofFn_succ, ← Multiset.cons_coe] using Multiset.pair_comm s t

/-- If every argument on the right is a variable, a recursive path comparison
of applications requires the left head to precede the right one. -/
theorem RpoLT.prec_of_forall_eq_var {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (h : RpoLT prec (func g ss) (func f ts)) (ht : ∀ i, ∃ x, ts i = var x) :
    prec ⟨m, g⟩ ⟨n, f⟩ := by
  rcases h.func_cases with ⟨j, hj⟩ | ⟨hp, _⟩ | ⟨_, ⟨j, w, hw⟩, _⟩
  · obtain ⟨x, hx⟩ := ht j
    simp only [hx, reduceCtorEq, not_rpoLT_var, or_self] at hj
  · exact hp
  · obtain ⟨x, hx⟩ := ht j
    exact (not_rpoLT_var (hx ▸ hw)).elim

/-- If every argument on the right is a variable, a lexicographic comparison
of applications requires the left head to precede the right one. -/
theorem LpoLT.prec_of_forall_eq_var {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (h : LpoLT prec (func g ss) (func f ts)) (ht : ∀ i, ∃ x, ts i = var x) :
    prec ⟨m, g⟩ ⟨n, f⟩ := by
  rcases lpoLT_func_func_iff.mp h with ⟨j, hj⟩ | ⟨hp, _⟩ | ⟨he, ⟨i, _, hi⟩, _⟩
  · obtain ⟨x, hx⟩ := ht j
    simp only [hx, reduceCtorEq, not_lpoLT_var, or_self] at hj
  · exact hp
  · obtain ⟨x, hx⟩ := ht (i.cast (congrArg Sigma.fst he))
    simp only [hx, not_lpoLT_var] at hi

/-- A decrease in the first argument suffices for a binary lexicographic comparison
when the new second argument lies below the original application. -/
theorem LpoLT.apply₂_of_left {f : L.Functions 2} {u v : L.Term α} (h : LpoLT prec s t)
    (hu : LpoLT prec u (f.apply₂ t v)) : LpoLT prec (f.apply₂ s u) (f.apply₂ t v) := by
  unfold Functions.apply₂ at *
  exact .lex 0 (by simp) h (Fin.forall_fin_two.mpr ⟨.of_arg _ _ 0 h, hu⟩)

section DecidableEq

variable [DecidableEq α]

/-- Every variable of the smaller term occurs in the larger one in the recursive path order. -/
theorem RpoLT.varFinset_subset (h : RpoLT prec s t) : s.varFinset ⊆ t.varFinset := by
  induction h with
  | arg f ts i => exact hasSubtermProperty_varFinset_subset.rel_func f ts i
  | of_arg f ts i _ ih => exact ih.trans (hasSubtermProperty_varFinset_subset.rel_func f ts i)
  | of_prec _ _ ih =>
    simpa only [Term.varFinset, biUnion_subset, mem_univ, forall_const] using ih
  | @multiset _ f ss ts X Y Z hx hs ht c _ ih =>
    have hm : Multiset.DershowitzManna (fun u v : L.Term α => u.varFinset ⊆ v.varFinset)
        (univ.val.map ss) (univ.val.map ts) :=
      Multiset.dershowitzManna_iff.mpr
        ⟨Z, Y, X, hx, hs, ht, fun y hy => ⟨_, (c y hy).property, ih y hy⟩⟩
    rw [Term.varFinset, biUnion_subset]
    intro j _
    obtain ⟨_, hu, hj⟩ := hm.exists_mem_eq_or_rel (Multiset.mem_map_of_mem ss (mem_univ_val j))
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hu
    exact (hj.elim (fun he => he ▸ Subset.rfl) id).trans
      (hasSubtermProperty_varFinset_subset.rel_func f ts i)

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
    have hm := Multiset.dershowitzManna_iff.2
      ⟨Z, Y, X, hx, hs, ht, fun y hy => ⟨_, (c y hy).property, h y hy⟩⟩
    refine ihN _ hm ss rfl fun j => ?_
    obtain ⟨_, hu, hj⟩ := hm.exists_mem_eq_or_rel (Multiset.mem_map_of_mem ss (mem_univ_val j))
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hu
    exact hj.elim (fun he => he ▸ hts i) (hts i).inv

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
  | var x => exact acc_rpoLT_var
  | func f ts ih => exact acc_rpoLT_func (hprec.apply _) ih

/-- The lexicographic path order of a well-founded precedence is well-founded, for any
signature and any type of variables. -/
theorem wellFounded_lpoLT (hprec : WellFounded prec) : WellFounded (LpoLT (α := α) prec) := by
  refine ⟨fun t => ?_⟩
  induction t with
  | var x => exact acc_lpoLT_var
  | func f ts ih => exact acc_lpoLT_func (hprec.apply _) ih

/-- If the precedence admits an infinite descending sequence of constants, the
recursive path order is not well-founded for any variable type, even an empty one. -/
theorem not_wellFounded_rpoLT {c : ℕ → L.Constants}
    (h : ∀ k, prec ⟨0, c (k + 1)⟩ ⟨0, c k⟩) : ¬ WellFounded (RpoLT (α := α) prec) := by
  intro hw
  obtain ⟨k, hk⟩ := WellFounded.not_rel_apply_succ (h := hw) fun k => (c k).term
  exact hk (.const_of_prec (h k))

/-- If the precedence admits an infinite descending sequence of constants, the
lexicographic path order is not well-founded for any variable type, even an empty one. -/
theorem not_wellFounded_lpoLT {c : ℕ → L.Constants}
    (h : ∀ k, prec ⟨0, c (k + 1)⟩ ⟨0, c k⟩) : ¬ WellFounded (LpoLT (α := α) prec) := by
  intro hw
  obtain ⟨k, hk⟩ := WellFounded.not_rel_apply_succ (h := hw) fun k => (c k).term
  exact hk (.const_of_prec (h k))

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
