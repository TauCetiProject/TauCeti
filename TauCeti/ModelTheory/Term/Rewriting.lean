/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
import TauCeti.ModelTheory.Term.Substitution
public import TauCeti.ModelTheory.Term.Symbols
import Mathlib.Data.Finset.Piecewise

/-!
# Term rewriting and reduction orders

A relation `r` on the terms `L.Term α` is read "`r s t`: `s` lies below `t`". This file defines
the monotone relations (replacing an argument of a term by a term below it gives a term below the
original), the relations with the subterm property (every argument of a term lies below the term)
and the stable relations (preserved by every substitution `σ : α → L.Term α`). It describes how
the subterm property interacts with variable occurrence. It defines the
one-step rewrite relation `Rewrites R` of a set of rules `R`, where `R l r` stands for the rule
`l → r`, and proves that a set of rules terminates exactly when its rules decrease in a
well-founded, monotone and stable strict order.
In a monotone relation a term cannot lie below an accessible argument of its own.
Without positive-arity symbols, monotonicity and the subterm property are automatic.
Without variables, every relation is stable.

## Main definitions

* `TauCeti.IsMonotoneTermRel`: monotone relations on terms.
* `TauCeti.HasSubtermProperty`: relations with the subterm property.
* `TauCeti.IsStableTermRel`: relations preserved by substitution.
* `TauCeti.Rewrites`: the one-step rewrite relation of a set of rules.

## Main statements

* `TauCeti.isMonotoneTermRel_of_isEmpty_functions_succ`,
  `TauCeti.hasSubtermProperty_of_isEmpty_functions_succ` and
  `TauCeti.isStableTermRel_of_isEmpty` give the cases with no arguments or no variables.
* `TauCeti.isMonotoneTermRel_invImage_lt`: comparing terms by a weight is monotone if the weight
  of an application is a strictly monotone function of the weights of its arguments. By
  `TauCeti.IsMonotoneTermRel.flip`, so is the converse comparison.
* `TauCeti.IsMonotoneTermRel.not_rel_func_of_acc` excludes descent from an accessible
  argument to the whole application.
* `TauCeti.hasSubtermProperty_varFinset_subset`: every variable in an argument occurs in
  the whole term.
* `TauCeti.rel_var_of_mem_varFinset`: a variable lies below every term that properly
  contains it if it lies below its immediate parents and comparisons from it pass from
  arguments to their parent.
* `TauCeti.rel_var_iff_mem_varFinset_and_ne`: this characterizes comparisons from the
  variable if they preserve its occurrence and exclude self-comparison.
* `TauCeti.IsMonotoneTermRel.apply₁`, `TauCeti.IsMonotoneTermRel.apply₂_left` and
  `TauCeti.IsMonotoneTermRel.apply₂_right` lift a comparison through a unary symbol
  or either argument of a binary symbol.
* `TauCeti.HasSubtermProperty.apply₁`, `TauCeti.HasSubtermProperty.apply₂_left` and
  `TauCeti.HasSubtermProperty.apply₂_right` compare each argument to its unary or binary
  application.
* `TauCeti.IsMonotoneTermRel.func_eq_or_rel`: in a transitive monotone relation, a
  term whose arguments are equal to or below the arguments of a second term with the same head
  symbol is equal to or below the second term.
* `TauCeti.IsMonotoneTermRel.transGen`,
  `TauCeti.IsStableTermRel.transGen`: the transitive closure of a monotone or a
  stable relation is monotone or stable.
* `TauCeti.isMonotoneTermRel_flip_rewrites`,
  `TauCeti.isStableTermRel_flip_rewrites`: rewriting is monotone and stable.
* `TauCeti.Rewrites.of_rule` gives the rewrite step associated to a rule itself.
* `TauCeti.IsStableTermRel.varFinset_subset_of_rel`: in a stable strict order with the subterm
  property, a term below another has no variable outside the other.
* `TauCeti.Rewrites.varFinset_subset`,
  `TauCeti.Rewrites.functionsIn_subset`:
  when the right side of each rule has no variable outside its left side, a rewrite step creates
  no variable, and its result has only function symbols of the rewritten term or of a rule.
* `TauCeti.Rewrites.rel`: a rewrite step decreases in every monotone and stable
  relation in which the rules decrease.
* `TauCeti.wellFounded_rewrites_of_wellFounded`: rules decreasing in a well-founded,
  monotone and stable relation terminate, without requiring transitivity.
* `TauCeti.wellFounded_rewrites_iff`: a set of rules terminates if and only if its
  rules decrease in some well-founded, monotone and stable strict order.

## References

* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199-260: Definitions 11.7
  and 11.9, Lemma 11.10.
* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69-116:
  Lemma 2, Theorem 5 and its Corollary, Theorem 6, Definition 9.
-/

public section

namespace TauCeti

open FirstOrder Language Relation Term

variable {L : Language} {α : Type*}

/-- A relation on terms is monotone if replacing one argument of a term by a term below it gives a
term below the original. -/
def IsMonotoneTermRel (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) (s : L.Term α),
    r s (ts i) → r (func f (Function.update ts i s)) (func f ts)

/-- A relation on terms has the subterm property if every argument of a term lies below the
term. -/
def HasSubtermProperty (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n), r (ts i) (func f ts)

/-- A relation on terms is stable if it is preserved by every substitution. -/
def IsStableTermRel (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ (s t : L.Term α) (σ : α → L.Term α), r s t → r (s.subst σ) (t.subst σ)

/-- The one-step rewrite relation of a set of rules `R` (`R l r` for the rule `l → r`): an
instance of a rule by a substitution, applied at the root or inside one argument. -/
inductive Rewrites (R : L.Term α → L.Term α → Prop) : L.Term α → L.Term α → Prop
  | root {l r : L.Term α} (σ : α → L.Term α) : R l r → Rewrites R (l.subst σ) (r.subst σ)
  | arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {t : L.Term α} :
      Rewrites R (ts i) t → Rewrites R (func f ts) (func f (Function.update ts i t))

variable {r : L.Term α → L.Term α → Prop} {R : L.Term α → L.Term α → Prop}

/-- Unfolding lemma for `IsMonotoneTermRel`. -/
theorem isMonotoneTermRel_iff : IsMonotoneTermRel r ↔
    ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) (s : L.Term α),
      r s (ts i) → r (func f (Function.update ts i s)) (func f ts) := Iff.rfl

/-- Unfolding lemma for `HasSubtermProperty`. -/
theorem hasSubtermProperty_iff : HasSubtermProperty r ↔
    ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n), r (ts i) (func f ts) :=
  Iff.rfl

/-- Unfolding lemma for `IsStableTermRel`. -/
theorem isStableTermRel_iff : IsStableTermRel r ↔
    ∀ (s t : L.Term α) (σ : α → L.Term α), r s t → r (s.subst σ) (t.subst σ) := Iff.rfl

/-- With no function symbols of positive arity, every term relation has the subterm property. -/
theorem hasSubtermProperty_of_isEmpty_functions_succ [∀ n, IsEmpty (L.Functions (n + 1))] :
    HasSubtermProperty r := by
  rintro (_ | n) f ts i
  · exact Fin.elim0 i
  · exact isEmptyElim f

/-- With no function symbols of positive arity, every term relation is monotone. -/
theorem isMonotoneTermRel_of_isEmpty_functions_succ [∀ n, IsEmpty (L.Functions (n + 1))] :
    IsMonotoneTermRel r := by
  -- Even the empty relation has the subterm property, so there is no argument to replace.
  intro n f ts i
  exact False.elim (hasSubtermProperty_of_isEmpty_functions_succ (r := fun _ _ => False) f ts i)

/-- With no variables, the identity is the only substitution, so every relation is stable. -/
theorem isStableTermRel_of_isEmpty [IsEmpty α] : IsStableTermRel r := by
  intro s t σ
  rw [Subsingleton.elim σ var, subst_var, subst_var]
  exact id

/-- In a monotone relation, replacing one argument of a term by a term below the replaced one
gives a term below. -/
theorem IsMonotoneTermRel.func_update (h : IsMonotoneTermRel r) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) (i : Fin n) {s t : L.Term α} (hst : r s t) :
    r (func f (Function.update ts i s)) (func f (Function.update ts i t)) := by
  simpa using h f (Function.update ts i t) i s (by simpa using hst)

/-- The converse of a monotone relation is monotone. -/
theorem IsMonotoneTermRel.flip (h : IsMonotoneTermRel r) : IsMonotoneTermRel (flip r) :=
  fun f ts i s hs => by simpa [Function.flip_def] using h.func_update f ts i hs

/-- Comparing terms by a weight is monotone if the weight of an application is a strictly monotone
function of the weights of its arguments. Monotone functions do not suffice: for distinct unary
symbols `f` and `g`, the weight that is `1` on applications of `g` and `0` elsewhere puts a variable
`x` below `g(x)` but not `f(x)` below `f(g(x))`. -/
theorem isMonotoneTermRel_invImage_lt {M : Type*} [Preorder M] {w : L.Term α → M}
    (F : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M)
    (hF : ∀ {n : ℕ} (f : L.Functions n), StrictMono (F f))
    (hw : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α),
      w (func f ts) = F f fun i => w (ts i)) :
    IsMonotoneTermRel (InvImage (· < ·) w) := by
  intro n f ts i s hs
  simp only [InvImage] at hs ⊢
  rw [hw, hw, funext (Function.apply_update (fun _ => w) ts i s)]
  exact hF f (update_lt_self_iff.mpr hs)

/-- In a monotone relation, a term cannot lie below an accessible argument of its own. -/
theorem IsMonotoneTermRel.not_rel_func_of_acc (h : IsMonotoneTermRel r) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) (ha : Acc r (ts i)) :
    ¬ r (func f ts) (ts i) := by
  -- Iterating the context at position `i` would give an infinite descent.
  suffices ∀ t, Acc r t → ¬ r (func f (Function.update ts i t)) t by
    simpa using this _ ha
  intro t ht
  induction ht with
  | intro t _ ih => exact fun hr => ih _ hr (h.func_update f ts i hr)

/-- In a transitive monotone relation, a term whose arguments are equal to or below the
corresponding arguments of a second term with the same head symbol is equal to or below the
second term. -/
theorem IsMonotoneTermRel.func_eq_or_rel [IsTrans (L.Term α) r] (hmono : IsMonotoneTermRel r)
    {n : ℕ} (f : L.Functions n) {ss ts : Fin n → L.Term α}
    (h : ∀ i, ss i = ts i ∨ r (ss i) (ts i)) :
    func f ss = func f ts ∨ r (func f ss) (func f ts) := by
  classical
  -- Replace the arguments of `ss` by those of `ts` on a growing set of positions.
  suffices ∀ S : Finset (Fin n), func f ss = func f (S.piecewise ts ss) ∨
      r (func f ss) (func f (S.piecewise ts ss)) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.piecewise_insert]
    have hu : S.piecewise ts ss a = ss a := Finset.piecewise_eq_of_notMem _ _ _ ha
    rcases h a with he | hr
    · rwa [← he, ← hu, Function.update_eq_self]
    · have hstep := hmono.func_update f (S.piecewise ts ss) a hr
      rw [← hu, Function.update_eq_self] at hstep
      rcases ih with ih | ih
      · rw [ih]
        exact .inr hstep
      · exact .inr (_root_.trans ih hstep)

/-- In a relation with the subterm property, every argument of a term lies below the term. -/
theorem HasSubtermProperty.rel_func (h : HasSubtermProperty r) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) (i : Fin n) : r (ts i) (func f ts) :=
  h f ts i

/-- The argument of a unary application lies below the application. -/
theorem HasSubtermProperty.apply₁ (h : HasSubtermProperty r) (g : L.Functions 1)
    {t : L.Term α} : r t (g.apply₁ t) := by
  simpa only [Functions.apply₁, Matrix.cons_val_zero] using h.rel_func g ![t] 0

/-- The first argument of a binary application lies below the application. -/
theorem HasSubtermProperty.apply₂_left (h : HasSubtermProperty r) (f : L.Functions 2)
    {s t : L.Term α} : r s (f.apply₂ s t) := by
  simpa only [Functions.apply₂, Matrix.cons_val_zero] using h.rel_func f ![s, t] 0

/-- The second argument of a binary application lies below the application. -/
theorem HasSubtermProperty.apply₂_right (h : HasSubtermProperty r) (f : L.Functions 2)
    {s t : L.Term α} : r t (f.apply₂ s t) := by
  simpa only [Functions.apply₂, Matrix.cons_val_one, Matrix.cons_val_zero] using
    h.rel_func f ![s, t] 1

/-- Unary function symbols preserve every monotone relation on terms. -/
theorem IsMonotoneTermRel.apply₁ (h : IsMonotoneTermRel r) (g : L.Functions 1)
    {s t : L.Term α} (hst : r s t) : r (g.apply₁ s) (g.apply₁ t) := by
  simpa only [Functions.apply₁, Matrix.vecCons, Fin.update_cons_zero] using
    h.func_update g ![t] 0 hst

/-- A binary function symbol preserves a monotone relation in its first argument. -/
theorem IsMonotoneTermRel.apply₂_left (h : IsMonotoneTermRel r) (f : L.Functions 2)
    (u : L.Term α) {s t : L.Term α} (hst : r s t) : r (f.apply₂ s u) (f.apply₂ t u) := by
  simpa only [Functions.apply₂, Matrix.vecCons, Fin.update_cons_zero] using
    h.func_update f ![t, u] 0 hst

/-- A binary function symbol preserves a monotone relation in its second argument. -/
theorem IsMonotoneTermRel.apply₂_right (h : IsMonotoneTermRel r) (f : L.Functions 2)
    (u : L.Term α) {s t : L.Term α} (hst : r s t) : r (f.apply₂ u s) (f.apply₂ u t) := by
  simpa only [Functions.apply₂, Matrix.vecCons, ← Fin.cons_update, Fin.update_cons_zero] using
    h.func_update f ![u, t] (Fin.succ 0) hst

/-- Inclusion of variable sets has the subterm property. -/
theorem hasSubtermProperty_varFinset_subset [DecidableEq α] :
    HasSubtermProperty (fun s t : L.Term α => s.varFinset ⊆ t.varFinset) := by
  rw [hasSubtermProperty_iff]
  intro _ _ ts i
  rw [Term.varFinset]
  exact Finset.subset_biUnion_of_mem (fun j => (ts j).varFinset) (Finset.mem_univ i)

section

variable [DecidableEq α] {x : α} {t : L.Term α}
  (arg : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n),
    var x = ts i → r (var x) (func f ts))
  (step : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n),
    r (var x) (ts i) → r (var x) (func f ts))

include arg step

/-- If `var x` lies below its immediate parents and comparisons from it pass from arguments
to their parent, it lies below every term that properly contains it. -/
theorem rel_var_of_mem_varFinset
    (hx : x ∈ t.varFinset) (hne : var x ≠ t) : r (var x) t := by
  induction t with
  | var => simp_all
  | func f ts ih =>
    rw [Term.varFinset] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rcases eq_or_ne (var x) (ts i) with he | he
    · exact arg f ts i he
    · exact step f ts i (ih i hi he)

/-- Suppose `var x` lies below its immediate parents and comparisons from it pass from
arguments to their parent. If a comparison with `t` implies occurrence and `var x` does
not lie below itself, it lies below `t` exactly when it occurs properly in `t`. -/
theorem rel_var_iff_mem_varFinset_and_ne
    (hsub : r (var x) t → (var x : L.Term α).varFinset ⊆ t.varFinset)
    (hirr : ¬ r (var x) (var x)) : r (var x) t ↔ x ∈ t.varFinset ∧ var x ≠ t := by
  refine ⟨fun h => ⟨hsub h (by simp), ?_⟩, fun ⟨hx, hne⟩ =>
    rel_var_of_mem_varFinset arg step hx hne⟩
  rintro rfl
  exact hirr h

end

/-- In a transitive relation with the subterm property, a variable of a term is the term itself or
lies below it. -/
theorem HasSubtermProperty.var_eq_or_rel_of_mem_varFinset [DecidableEq α] [IsTrans (L.Term α) r]
    (hsub : HasSubtermProperty r) {t : L.Term α} {x : α} (hx : x ∈ t.varFinset) :
    var x = t ∨ r (var x) t := by
  induction t with
  | var y =>
    simp only [varFinset, Finset.mem_singleton] at hx
    exact .inl (congrArg var hx)
  | func f ts ih =>
    simp only [varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    refine .inr ?_
    rcases ih i hi with h | h
    · exact h ▸ hsub.rel_func f ts i
    · exact _root_.trans h (hsub.rel_func f ts i)

/-- The transitive closure of a monotone relation is monotone. -/
theorem IsMonotoneTermRel.transGen (h : IsMonotoneTermRel r) : IsMonotoneTermRel (TransGen r) :=
  fun f ts i s hs => by
    simpa [Function.onFun] using TransGen.lift (fun u => func f (Function.update ts i u))
      (fun _ _ hab => h.func_update f ts i hab) _ _ hs

/-- The transitive closure of a stable relation is stable. -/
theorem IsStableTermRel.transGen (h : IsStableTermRel r) : IsStableTermRel (TransGen r) :=
  fun _ _ σ hst => TransGen.lift (fun u => u.subst σ) (fun a b hab => h a b σ hab) _ _ hst

/-- Every rule gives a rewrite step with its variables unchanged. -/
theorem Rewrites.of_rule {l t : L.Term α} (h : R l t) : Rewrites R l t := by
  simpa only [subst_var] using Rewrites.root var h

/-- A rewrite step stays a rewrite step after a substitution. -/
theorem Rewrites.subst {s t : L.Term α} (h : Rewrites R s t) (τ : α → L.Term α) :
    Rewrites R (s.subst τ) (t.subst τ) := by
  induction h with
  | root σ hR => simpa using Rewrites.root (fun a => (σ a).subst τ) hR
  | @arg n f ts i u _ ih =>
    have e : (fun j => (Function.update ts i u j).subst τ) =
        Function.update (fun j => (ts j).subst τ) i (u.subst τ) :=
      funext (Function.apply_update (fun _ v => v.subst τ) ts i u)
    simpa only [Term.subst, e] using Rewrites.arg f _ i ih

/-- If every variable of the right side of each rule occurs in its left side, a rewrite step does
not create variables. -/
theorem Rewrites.varFinset_subset [DecidableEq α]
    (hR : ∀ l r', R l r' → r'.varFinset ⊆ l.varFinset) {s t : L.Term α} (h : Rewrites R s t) :
    t.varFinset ⊆ s.varFinset := by
  induction h with
  | root σ h =>
    simpa only [varFinset_subst] using Finset.biUnion_subset_biUnion_of_subset_left _ (hR _ _ h)
  | @arg n f ts i u _ ih =>
    simp only [varFinset]
    refine Finset.biUnion_subset.2 fun j _ => ?_
    have hj := Finset.subset_biUnion_of_mem (fun k => (ts k).varFinset) (Finset.mem_univ j)
    rcases eq_or_ne j i with rfl | hji
    · simpa using ih.trans hj
    · simpa [hji] using hj

/-- In a stable strict order with the subterm property, a term below another has no variable
outside the other (Dershowitz 1987, Lemma 2). -/
theorem IsStableTermRel.varFinset_subset_of_rel [DecidableEq α] [IsStrictOrder (L.Term α) r]
    (hstab : IsStableTermRel r) (hsub : HasSubtermProperty r) {s t : L.Term α} (h : r s t) :
    s.varFinset ⊆ t.varFinset := by
  intro x hx
  by_contra hxt
  -- Substituting `t` for `x` fixes `t` and makes `t` a subterm of the image of `s`.
  let σ := Function.update (var : α → L.Term α) x t
  have ht : t.subst σ = t := by
    rw [subst_congr (g := var) fun a ha => Function.update_of_ne (ne_of_mem_of_not_mem ha hxt) _ _,
      subst_var]
  have hst := isStableTermRel_iff.1 hstab s t σ h
  rw [ht] at hst
  have hσ : (var x).subst σ = t := by simp [σ]
  rcases hsub.var_eq_or_rel_of_mem_varFinset hx with hs | hs
  · rw [← hs, hσ] at hst
    exact irrefl _ hst
  · have hts := isStableTermRel_iff.1 hstab _ _ σ hs
    rw [hσ] at hts
    exact irrefl _ (_root_.trans hts hst)

/-- If every variable of the right side of each rule occurs in its left side, every function
symbol of the result of a rewrite step occurs in the rewritten term or in the right side of a
rule. -/
theorem Rewrites.functionsIn_subset [DecidableEq α]
    (hR : ∀ l r', R l r' → r'.varFinset ⊆ l.varFinset) {s t : L.Term α} (h : Rewrites R s t) :
    t.functionsIn ⊆ s.functionsIn ∪ ⋃ (l) (r') (_ : R l r'), r'.functionsIn := by
  induction h with
  | @root l r' σ h =>
    rw [functionsIn_subst, functionsIn_subst]
    refine Set.union_subset (fun x hx => .inr (Set.mem_iUnion₂.2 ⟨l, r', Set.mem_iUnion.2 ⟨h, hx⟩⟩))
      (Set.iUnion₂_subset fun a ha => ?_)
    exact Set.subset_union_of_subset_left (Set.subset_union_of_subset_right
      (Set.subset_iUnion₂_of_subset (t := fun a (_ : a ∈ l.varFinset) => (σ a).functionsIn) a
        (hR _ _ h ha) le_rfl) _) _
  | @arg n f ts i u _ ih =>
    simp only [functionsIn_func]
    refine Set.union_subset (fun x hx => .inl (.inl hx)) (Set.iUnion_subset fun j => ?_)
    have hj : (ts j).functionsIn ⊆ {⟨n, f⟩} ∪ ⋃ k, (ts k).functionsIn :=
      Set.subset_union_of_subset_right (Set.subset_iUnion (fun k => (ts k).functionsIn) j) _
    rcases eq_or_ne j i with rfl | hji
    · simpa using ih.trans (Set.union_subset_union_left _ hj)
    · simpa [hji] using hj.trans Set.subset_union_left

/-- Rewriting is monotone: rewriting one argument of a term rewrites the term. -/
theorem isMonotoneTermRel_flip_rewrites : IsMonotoneTermRel (flip (Rewrites R)) :=
  fun f ts i _ h => Rewrites.arg f ts i h

/-- Rewriting is stable under substitution. -/
theorem isStableTermRel_flip_rewrites : IsStableTermRel (flip (Rewrites R)) :=
  fun _ _ σ h => Rewrites.subst h σ

/-- A rewrite step decreases in every monotone and stable relation in which every rule
decreases. -/
theorem Rewrites.rel (hmono : IsMonotoneTermRel r) (hstab : IsStableTermRel r)
    (hR : ∀ l r', R l r' → r r' l) {s t : L.Term α} (h : Rewrites R s t) : r t s := by
  induction h with
  | root σ h => exact hstab _ _ σ (hR _ _ h)
  | arg f ts i _ ih => exact hmono f ts i _ ih

/-- A set of rules terminates if every rule decreases in a well-founded, monotone and stable
relation. The relation need not be transitive. -/
theorem wellFounded_rewrites_of_wellFounded (hwf : WellFounded r)
    (hmono : IsMonotoneTermRel r) (hstab : IsStableTermRel r)
    (hR : ∀ l r', R l r' → r r' l) : WellFounded (flip (Rewrites R)) :=
  Subrelation.wf (fun h => h.rel hmono hstab hR) hwf

/-- A set of rules terminates exactly when its rules decrease in some reduction order: a
well-founded strict order on terms that is monotone and stable. -/
theorem wellFounded_rewrites_iff (R : L.Term α → L.Term α → Prop) :
    WellFounded (flip (Rewrites R)) ↔
      ∃ r : L.Term α → L.Term α → Prop, IsStrictOrder (L.Term α) r ∧ WellFounded r ∧
        IsMonotoneTermRel r ∧ IsStableTermRel r ∧ ∀ l r', R l r' → r r' l := by
  constructor
  · intro hwf
    refine ⟨TransGen (flip (Rewrites R)),
      { toIrrefl := hwf.transGen.irrefl, toIsTrans := ⟨fun _ _ _ => TransGen.trans⟩ },
      hwf.transGen, isMonotoneTermRel_flip_rewrites.transGen,
      isStableTermRel_flip_rewrites.transGen, fun l r' h => .single ?_⟩
    -- `flip (Rewrites R) r' l` is `Rewrites R l r'`.
    exact Rewrites.of_rule h
  · rintro ⟨r, -, hwf, hmono, hstab, hR⟩
    exact wellFounded_rewrites_of_wellFounded hwf hmono hstab hR

end TauCeti
