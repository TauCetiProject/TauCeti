/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.Substitution
public import TauCeti.ModelTheory.Term.Symbols

/-!
# Rewriting first-order terms

A rewrite step applies an instance of a rule either at the root or inside a function argument.
Rules are oriented from the term being replaced to its replacement. Relations used to prove
termination are oriented from a smaller term to a larger one. In particular, the converse of
the rewrite relation is monotone in the ordering convention.

Rewriting is stable under substitution. When every variable on the right of a rule also occurs
on its left, a rewrite step introduces no variables and can introduce only function symbols from
the right-hand sides of the rules. These bounds allow rewrite sequences to be studied over a
restricted alphabet.

## References

* J. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), Definitions 11.6, 11.7 and 11.9.
* N. Dershowitz, *Termination of rewriting*, J. Symbolic Comput. 3 (1987), Lemma 2 and Definition 9.
-/

public section

namespace FirstOrder.Language.Term

variable {L : Language} {α : Type*} {r R : L.Term α → L.Term α → Prop}

/-- Replacing one argument by a smaller term gives a smaller function application. -/
structure IsMonotoneTermRel (r : L.Term α → L.Term α → Prop) : Prop where
  /-- A comparison in one argument lifts to the function application. -/
  update {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {s : L.Term α} :
    r s (ts i) → r (func f (Function.update ts i s)) (func f ts)

/-- Each immediate subterm lies below the function application containing it. -/
structure HasSubtermProperty (r : L.Term α → L.Term α → Prop) : Prop where
  /-- The argument at any position lies below the application. -/
  arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) : r (ts i) (func f ts)

/-- A comparison between terms is preserved by all simultaneous substitutions. -/
structure IsStableTermRel (r : L.Term α → L.Term α → Prop) : Prop where
  /-- Substitute in both terms of a comparison. -/
  subst {s t : L.Term α} : r s t → ∀ σ : α → L.Term α, r (s.subst σ) (t.subst σ)

/-- A substitution image of an occurring variable lies below or equals the substituted term
in a transitive relation with the subterm property. -/
theorem HasSubtermProperty.reflGen_subst_of_mem_varFinset {β : Type*} [DecidableEq β]
    [IsTrans (L.Term α) r] (hr : HasSubtermProperty r) {t : L.Term β} {a : β}
    (ha : a ∈ t.varFinset) (σ : β → L.Term α) : Relation.ReflGen r (σ a) (t.subst σ) := by
  induction t with
  | var b =>
    have hab : a = b := by simpa using ha
    subst b
    exact .refl
  | func f ts ih =>
    obtain ⟨i, hi⟩ : ∃ i, a ∈ (ts i).varFinset := by simpa using ha
    have harg := hr.arg f (fun j ↦ (ts j).subst σ) i
    rw [subst]
    have hchild := ih i hi
    rw [Relation.reflGen_iff] at hchild
    rcases hchild with heq | hlt
    · exact .single (by grind)
    · exact .single (_root_.trans hlt harg)

/-- In an irreflexive, transitive, substitution-stable relation with the subterm property,
every variable of the smaller term occurs in the larger term. -/
theorem IsStableTermRel.varFinset_subset [DecidableEq α] [IsTrans (L.Term α) r] [Std.Irrefl r]
    (hr : IsStableTermRel r) (hsub : HasSubtermProperty r) {s t : L.Term α} (hst : r s t) :
    s.varFinset ⊆ t.varFinset := by
  intro a ha
  by_contra hat
  -- Insert the larger term at the extra variable. The larger term itself stays fixed.
  let σ : α → L.Term α := Function.update var a t
  have ht : t.subst σ = t := by
    refine Eq.trans (subst_congr ?_) (subst_var t)
    exact fun b hb ↦ Function.update_of_ne (ne_of_mem_of_not_mem hb hat) _ _
  have hts : Relation.ReflGen r t (s.subst σ) := by
    simpa [σ] using hsub.reflGen_subst_of_mem_varFinset ha σ
  have hlt : r (s.subst σ) t := ht ▸ hr.subst hst σ
  rw [Relation.reflGen_iff] at hts
  rcases hts with heq | hgt
  · exact irrefl t (heq ▸ hlt)
  · exact irrefl t (_root_.trans hgt hlt)

/-- One-step rewriting by a relation of oriented rules. A rule can be instantiated by any
substitution, and a rewrite within one argument lifts to the enclosing function application. -/
inductive Rewrites (R : L.Term α → L.Term α → Prop) : L.Term α → L.Term α → Prop
  /-- Apply a substitution instance of a rule at the root. -/
  | root {l r : L.Term α} (σ : α → L.Term α) : R l r → Rewrites R (l.subst σ) (r.subst σ)
  /-- Rewrite in a single argument of a function application. -/
  | arg {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {t : L.Term α} :
      Rewrites R (ts i) t → Rewrites R (func f ts) (func f (Function.update ts i t))

namespace Rewrites

/-- A rule itself is a rewrite step. -/
theorem of_rule {l r : L.Term α} (h : R l r) : Rewrites R l r := by
  simpa using root var h

/-- Rewriting in a fixed argument preserves the rewrite direction. -/
theorem isMonotoneTermRel (R : L.Term α → L.Term α → Prop) :
    IsMonotoneTermRel (flip (Rewrites R)) :=
  ⟨fun {_} f ts i {_} h ↦ arg f ts i h⟩

/-- Substituting in the source and target of a rewrite gives a rewrite step. -/
theorem isStableTermRel (R : L.Term α → L.Term α → Prop) :
    IsStableTermRel (Rewrites R) := by
  constructor
  intro s t h σ
  induction h with
  | root τ h =>
    simpa only [subst_subst] using root (fun a ↦ (τ a).subst σ) h
  | arg f ts i h ih =>
    rw [subst, subst_func_update]
    exact arg f (fun j ↦ (ts j).subst σ) i ih

/-- When each rule uses only its left-hand variables on the right, rewriting introduces
no new variables. -/
theorem varFinset_subset [DecidableEq α] {s t : L.Term α} (h : Rewrites R s t)
    (hvars : ∀ ⦃l r⦄, R l r → r.varFinset ⊆ l.varFinset) : t.varFinset ⊆ s.varFinset := by
  induction h with
  | root σ h =>
    simp only [varFinset_subst]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (hvars h)
  | arg f ts i h ih =>
    simp only [varFinset, Finset.biUnion_subset, Finset.mem_univ, true_imp_iff]
    intro j a ha
    rw [Function.pred_update (fun {_} (u : L.Term α) ↦ a ∈ u.varFinset)] at ha
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rcases ha with ⟨rfl, ha⟩ | ⟨_, ha⟩
    · exact ih ha
    · exact ha

/-- If the rules introduce no variables and all right-hand-side symbols lie in `F`, a rewrite
can only introduce symbols from `F`. -/
theorem functionsIn_subset [DecidableEq α] {s t : L.Term α} (h : Rewrites R s t)
    (hvars : ∀ ⦃l r⦄, R l r → r.varFinset ⊆ l.varFinset) {F : Set (Σ n, L.Functions n)}
    (hF : ∀ ⦃l r⦄, R l r → r.functionsIn ⊆ F) :
    t.functionsIn ⊆ s.functionsIn ∪ F := by
  induction h with
  | root σ h =>
    rw [functionsIn_subst, functionsIn_subst]
    refine Set.union_subset ((hF h).trans Set.subset_union_right) ?_
    intro g hg
    obtain ⟨a, ha, hg⟩ := Set.mem_iUnion₂.mp hg
    exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨a, hvars h ha, hg⟩))
  | arg f ts i h ih =>
    intro g hg
    simp only [functionsIn_func, Set.mem_union, Set.mem_iUnion] at hg ⊢
    rcases hg with hg | ⟨j, hj⟩
    · exact .inl (.inl hg)
    · rw [Function.pred_update (fun {_} (u : L.Term α) ↦ g ∈ u.functionsIn)] at hj
      rcases hj with ⟨rfl, hj⟩ | ⟨_, hj⟩
      · rcases ih hj with hj | hg
        · exact .inl (.inr ⟨j, hj⟩)
        · exact .inr hg
      · exact .inl (.inr ⟨j, hj⟩)

end Rewrites

end FirstOrder.Language.Term
