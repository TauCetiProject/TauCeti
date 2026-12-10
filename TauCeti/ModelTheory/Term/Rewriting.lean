/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Logic.Relation
import TauCeti.ModelTheory.Term.Substitution

/-!
# Term rewriting and reduction orders

A relation `r` on the terms `L.Term α` is read "`r s t`: `s` lies below `t`". This file defines
the monotone relations (replacing an argument of a term by a term below it gives a term below the
original), the relations with the subterm property (every argument of a term lies below the term)
and the stable relations (preserved by every substitution `σ : α → L.Term α`). It defines the
one-step rewrite relation `Rewrites R` of a set of rules `R`, where `R l r` stands for the rule
`l → r`, and proves that a set of rules terminates exactly when its rules decrease in a
well-founded, monotone and stable strict order.

## Main definitions

* `FirstOrder.Language.IsMonotoneTermRel`: monotone relations on terms.
* `FirstOrder.Language.HasSubtermProperty`: relations with the subterm property.
* `FirstOrder.Language.IsStableTermRel`: relations preserved by substitution.
* `FirstOrder.Language.Rewrites`: the one-step rewrite relation of a set of rules.

## Main statements

* `FirstOrder.Language.IsMonotoneTermRel.transGen`,
  `FirstOrder.Language.IsStableTermRel.transGen`: the transitive closure of a monotone or a
  stable relation is monotone or stable.
* `FirstOrder.Language.isMonotoneTermRel_flip_rewrites`,
  `FirstOrder.Language.isStableTermRel_flip_rewrites`: rewriting is monotone and stable.
* `FirstOrder.Language.Rewrites.rel`: a rewrite step decreases in every monotone and stable
  relation in which the rules decrease.
* `FirstOrder.Language.wellFounded_rewrites_iff`: a set of rules terminates if and only if its
  rules decrease in some well-founded, monotone and stable strict order.

## References

* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199-260: Definitions 11.7
  (p. 48) and 11.9, Lemma 11.10 (p. 49).
* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69-116:
  Theorem 5 and its Corollary (p. 76), Theorem 6 (p. 77), Definition 9 (p. 80).
-/

public section

namespace FirstOrder.Language

open Relation Term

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

/-- In a monotone relation, replacing one argument of a term by a term below the replaced one
gives a term below. -/
theorem IsMonotoneTermRel.func_update (h : IsMonotoneTermRel r) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) (i : Fin n) {s t : L.Term α} (hst : r s t) :
    r (func f (Function.update ts i s)) (func f (Function.update ts i t)) := by
  simpa using h f (Function.update ts i t) i s (by simpa using hst)

/-- In a relation with the subterm property, every argument of a term lies below the term. -/
theorem HasSubtermProperty.rel_func (h : HasSubtermProperty r) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) (i : Fin n) : r (ts i) (func f ts) :=
  h f ts i

/-- The transitive closure of a monotone relation is monotone. -/
theorem IsMonotoneTermRel.transGen (h : IsMonotoneTermRel r) : IsMonotoneTermRel (TransGen r) :=
  fun f ts i s hs => by
    simpa [Function.onFun] using TransGen.lift (fun u => func f (Function.update ts i u))
      (fun _ _ hab => h.func_update f ts i hab) _ _ hs

/-- The transitive closure of a stable relation is stable. -/
theorem IsStableTermRel.transGen (h : IsStableTermRel r) : IsStableTermRel (TransGen r) :=
  fun _ _ σ hst => TransGen.lift (fun u => u.subst σ) (fun a b hab => h a b σ hab) _ _ hst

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
    -- `flip (Rewrites R) r' l` is `Rewrites R l r'`, and a rule is its instance by `var`.
    exact (by simpa only [subst_var] using Rewrites.root var h : Rewrites R l r')
  · rintro ⟨r, -, hwf, hmono, hstab, hR⟩
    exact Subrelation.wf (fun h => h.rel hmono hstab hR) hwf

end FirstOrder.Language
