/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Term.Rewriting
import TauCeti.ModelTheory.Term.Substitution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One-step rewriting and nontermination

For distinct constants `a` and `b`, the rule `f(x,a) → a` applies to `f(a,a)` and leaves
`f(a,b)` irreducible. An extra variable on the right of `a → x` lets `a` rewrite to any term.
Swapping two distinct variables shows why the order in `TauCeti.wellFounded_rewrites_iff`
must be stable under substitution. The expansion `a → f(a)` cannot decrease in any
well-founded monotone relation.
-/

open FirstOrder Language Term TauCeti

variable {L : Language} {α : Type*}

-- The second argument must be a, even when the first argument is already a.
example (f : L.Functions 2) {a b : L.Constants} (hab : a ≠ b) (x : α) :
    let R : L.Term α → L.Term α → Prop := fun l r => l = f.apply₂ (var x) a.term ∧ r = a.term
    Rewrites R (f.apply₂ a.term a.term) a.term ∧ ∀ t, ¬ Rewrites R (f.apply₂ a.term b.term) t := by
  intro R
  constructor
  · have h : R (f.apply₂ (var x) a.term) a.term := ⟨rfl, rfl⟩
    simpa using Rewrites.root (fun _ => a.term) h
  · intro t ht
    suffices ∀ s u, Rewrites R s u → s ≠ f.apply₂ a.term b.term ∧
        ∀ c : L.Constants, s ≠ c.term from (this _ _ ht).1 rfl
    intro s u hu
    induction hu with
    | root σ h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [subst_functions_apply₂, subst_constants]
      simp [Functions.apply₂, Constants.term, funext_iff, Fin.forall_fin_two, hab]
    | arg g ts i _ ih =>
      constructor
      · intro he
        rw [Functions.apply₂] at he
        cases he
        match i with
        | 0 => exact ih.2 a (by simp)
        | 1 => exact ih.2 b (by simp)
      · intro c he
        rw [Constants.term] at he
        cases he
        exact Fin.elim0 i

-- An extra variable allows even the identity step.
example (a : L.Constants) (x : α) :
    let R : L.Term α → L.Term α → Prop := fun l r => l = a.term ∧ r = var x
    (∀ t, Rewrites R a.term t) ∧ ¬ WellFounded (flip (Rewrites R)) := by
  intro R
  have hall (t : L.Term α) : Rewrites R a.term t := by
    have h : R a.term (var x) := ⟨rfl, rfl⟩
    simpa using Rewrites.root (fun _ => t) h
  refine ⟨hall, fun hw => hw.irrefl.irrefl a.term ?_⟩
  simpa only [flip] using hall a.term

-- Weight position i by i + 1 and assign y a larger value than x.
example (g : L.Functions 2) {x y : α} (hxy : x ≠ y) :
    let R : L.Term α → L.Term α → Prop := fun l r =>
      l = g.apply₂ (var x) (var y) ∧ r = g.apply₂ (var y) (var x)
    ¬ WellFounded (flip (Rewrites R)) ∧ ∃ r : L.Term α → L.Term α → Prop,
      IsStrictOrder _ r ∧ WellFounded r ∧ IsMonotoneTermRel r ∧ ¬ IsStableTermRel r ∧
      ∀ l r', R l r' → r r' l := by
  classical
  intro R
  have hR : R (g.apply₂ (var x) (var y)) (g.apply₂ (var y) (var x)) := ⟨rfl, rfl⟩
  have hstep := Rewrites.of_rule hR
  have hback : Rewrites R (g.apply₂ (var y) (var x)) (g.apply₂ (var x) (var y)) := by
    simpa [hxy] using hstep.subst (fun z => if z = y then var x else var y)
  have hn : ¬ WellFounded (flip (Rewrites R)) := by
    intro hw
    have h := hw.asymm.asymm (g.apply₂ (var x) (var y)) (g.apply₂ (var y) (var x))
    simp only [flip] at h
    exact h hback hstep
  let S : L.Structure ℕ := ⟨fun _ v => ∑ i, (i.val + 1) * v i, fun _ _ => False⟩
  have hmap {n} (f : L.Functions n) (v : Fin n → ℕ) :
      Structure.funMap f v = ∑ i, (i.val + 1) * v i := by simp only [S, Structure.funMap]
  let w : L.Term α → ℕ := realize (fun z => if z = y then 1 else 0)
  let r := InvImage (· < ·) w
  have hw : WellFounded r := InvImage.wf w Nat.lt_wfRel.wf
  have hm : IsMonotoneTermRel r :=
    isMonotoneTermRel_invImage_lt (fun _ v => ∑ i, (i.val + 1) * v i)
      (fun _ _ _ h => by
        obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
        exact Fintype.sum_strictMono (Pi.lt_def.2 ⟨fun j => Nat.mul_le_mul_left _ (hle j),
          i, Nat.mul_lt_mul_of_pos_left hi (Nat.succ_pos _)⟩))
      (fun f ts => by simp only [w, realize_func, hmap])
  have hd : ∀ l r', R l r' → r r' l := by
    rintro _ _ ⟨rfl, rfl⟩
    simp [r, InvImage, w, hmap, Fin.sum_univ_two, hxy]
  exact ⟨hn, r, inferInstance, hw, hm,
    fun h => hn (wellFounded_rewrites_of_wellFounded hw hm h hd), hd⟩

-- Rewriting inside the argument of f repeats the expansion indefinitely.
example (f : L.Functions 1) (a : L.Constants) :
    let R : L.Term α → L.Term α → Prop := fun l r => l = a.term ∧ r = f.apply₁ a.term
    ¬ WellFounded (flip (Rewrites R)) ∧ ∀ r : L.Term α → L.Term α → Prop,
      IsMonotoneTermRel r → WellFounded r → ¬ r (f.apply₁ a.term) a.term := by
  intro R
  have hnot (r : L.Term α → L.Term α → Prop) (hm : IsMonotoneTermRel r) (hw : WellFounded r) :
      ¬ r (f.apply₁ a.term) a.term := by
    simpa [Functions.apply₁] using hm.not_rel_func_of_acc f ![a.term] 0 (hw.apply _)
  refine ⟨fun hw => hnot _ isMonotoneTermRel_flip_rewrites hw ?_, hnot⟩
  have h : R a.term (f.apply₁ a.term) := ⟨rfl, rfl⟩
  simpa only [flip] using Rewrites.of_rule h
