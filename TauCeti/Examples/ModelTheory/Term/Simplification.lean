/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Term.Simplification
import TauCeti.ModelTheory.Syntax
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counterexamples for simplification orders

Dropping monotonicity, the subterm property, finiteness of the variables or finiteness of
the function symbols from `TauCeti.wellFounded_of_isSimplification` allows infinite descent.
The example with infinitely many constants also shows why
`TauCeti.wellFounded_rewrites_of_isSimplification` requires a finite set of rules.
-/

open FirstOrder Language Term TauCeti

variable {L : Language} {α : Type*}

-- For distinct f and g, the iterates of f on a have ranks (1, k), their images under g have
-- ranks (2, -k), and applying f once more gives the same rank (3, 0) for all k.
example {f g : L.Functions 1} (hfg : f ≠ g) (a : L.Constants) :
    let u : ℕ → L.Term α := fun k => g.apply₁ (f.apply₁^[k] a.term)
    ∃ r : L.Term α → L.Term α → Prop, IsStrictOrder _ r ∧ HasSubtermProperty r ∧
      (∀ k, r (u (k + 1)) (u k)) ∧ ¬ r (f.apply₁ (u 1)) (f.apply₁ (u 0)) ∧
      ¬ r (f.apply₁ (u 0)) (f.apply₁ (u 1)) ∧ ¬ IsMonotoneTermRel r ∧ ¬ WellFounded r := by
  classical
  intro u
  let unary (c : L.Functions 1) (x : ℕ ×ₗ ℤ) :=
    if c = g then toLex ((ofLex x).1 + 1, -(ofLex x).2)
    else if (ofLex x).1 = 1 then toLex (1, (ofLex x).2 + 1)
    else toLex ((ofLex x).1 + 1, 0)
  let S : L.Structure (ℕ ×ₗ ℤ) := {
    funMap := fun {n} => match n with
      | 1 => fun c v => unary c (v 0)
      | _ => fun _ v => toLex ((∑ i, (ofLex (v i)).1) + 1, 0)
    RelMap := fun _ _ => False }
  let w : L.Term α → ℕ ×ₗ ℤ := realize (fun _ => toLex (1, 0))
  let r := InvImage (· < ·) w
  -- The unary branch of S reads the only coordinate of the argument tuple.
  have hu (c : L.Functions 1) (v : Fin 1 → ℕ ×ₗ ℤ) : Structure.funMap c v = unary c (v 0) := by
    simp only [S, Structure.funMap]
  have hsub : HasSubtermProperty r := by
    rw [hasSubtermProperty_iff]
    intro n c ts i
    simp only [r, InvImage, w, realize_func]
    match n with
    | 0 => exact Fin.elim0 i
    | 1 =>
      rw [Subsingleton.elim i 0, hu, Prod.Lex.lt_iff]
      unfold unary
      split_ifs <;> simp [*]
    | n + 2 =>
      -- Here the non-unary branch of S gives the sum of first coordinates plus one.
      simp only [S, Structure.funMap, Prod.Lex.lt_iff, ofLex_toLex]
      exact Or.inl (Nat.lt_succ_of_le (Finset.single_le_sum
        (f := fun j => (ofLex (w (ts j))).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have hmap (c : L.Functions 1) (t : L.Term α) : w (c.apply₁ t) = unary c (w t) := by
    simp [w, hu]
  have hf (k : ℕ) : w (f.apply₁^[k] a.term) = toLex (1, (k : ℤ)) := by
    induction k with
    | zero =>
      -- The nullary branch of S assigns (1, 0) to each constant by the empty sum.
      simp [w, constantMap, S, Structure.funMap]
    | succ k ih => simp [Function.iterate_succ_apply', hmap, ih, unary, hfg]
  have hg (k : ℕ) : w (u k) = toLex (2, -(k : ℤ)) := by simp [u, hmap, hf, unary]
  have hd (k : ℕ) : r (u (k + 1)) (u k) := by simp [r, InvImage, hg, Prod.Lex.toLex_lt_toLex]
  have he (k : ℕ) : w (f.apply₁ (u k)) = toLex (3, 0) := by simp [hmap, hg, unary, hfg]
  have hn (j k : ℕ) : ¬ r (f.apply₁ (u j)) (f.apply₁ (u k)) := by simp [r, InvImage, he]
  refine ⟨r, inferInstance, hsub, hd, hn 1 0, hn 0 1, fun hm => hn 1 0 ?_, fun hw => ?_⟩
  · simpa [Functions.apply₁, Function.update_eq_const_of_subsingleton,
      Matrix.vec_single_eq_const, ← Function.const_def] using hm.func_update f ![u 0] 0 (hd 0)
  · exact (wellFounded_iff_isEmpty_descending_chain.mp hw).elim ⟨u, hd⟩

-- Reverse size puts f(a) below a.
example (f : L.Functions 1) (a : L.Constants) :
    let r : L.Term α → L.Term α → Prop := InvImage (· > ·) (fun t => t.toPlaneTree.size)
    IsStrictOrder _ r ∧ IsMonotoneTermRel r ∧ ¬ HasSubtermProperty r ∧ ¬ WellFounded r := by
  intro r
  have hm : IsMonotoneTermRel r := isMonotoneTermRel_size_toPlaneTree_gt
  have h : r (func f ![a.term]) (![a.term] 0) := by simp [r, InvImage]
  refine ⟨inferInstance, hm, fun hs => ?_, fun hw =>
      hm.not_rel_func_of_acc f ![a.term] 0 (hw.apply _) h⟩
  exact asymm h (hs.rel_func f ![a.term] 0)

-- With no function symbols, reverse the order of the variable indices.
example :
    let r := InvImage (· > ·) (toVar : Language.empty.Term ℕ → ℕ)
    IsStrictOrder _ r ∧ IsMonotoneTermRel r ∧ HasSubtermProperty r ∧ ¬ WellFounded r := by
  intro r
  refine ⟨inferInstance, isMonotoneTermRel_of_isEmpty_functions_succ,
    hasSubtermProperty_of_isEmpty_functions_succ, fun hw => ?_⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hw).elim
    ⟨var, fun k => by simp [r, InvImage]⟩

-- The constants alone give both an infinite descent and an infinite system of decreasing rules.
example :
    let c : ℕ → (constantsOn ℕ).Term Empty := fun k => Constants.term k
    let R := fun l r => ∃ k, l = c k ∧ r = c (k + 1)
    ∃ r : (constantsOn ℕ).Term Empty → (constantsOn ℕ).Term Empty → Prop,
      IsStrictOrder _ r ∧ IsMonotoneTermRel r ∧ HasSubtermProperty r ∧ IsStableTermRel r ∧
      (∀ j k, r (c j) (c k) ↔ k < j) ∧ ¬ WellFounded r ∧ (∀ l t, R l t → r t l) ∧
      {p : (constantsOn ℕ).Term Empty × (constantsOn ℕ).Term Empty | R p.1 p.2}.Infinite ∧
      ¬ WellFounded (flip (Rewrites R)) := by
  intro c R
  let w : (constantsOn ℕ).Term Empty → ℕ := realize Empty.elim
  let r := InvImage (· > ·) w
  have hm : IsMonotoneTermRel r := isMonotoneTermRel_of_isEmpty_functions_succ
  have hs : HasSubtermProperty r := hasSubtermProperty_of_isEmpty_functions_succ
  have ht : IsStableTermRel r := isStableTermRel_of_isEmpty
  -- In constantsOnSelfStructure the coercion of a constant is its index.
  have hwc (j : ℕ) : w (c j) = j := by
    simp only [w, c, realize_constants (L := constantsOn ℕ) (c := j),
      constantMap, Structure.funMap, id_eq]
  have hc (j k : ℕ) : r (c j) (c k) ↔ k < j := by simp [r, InvImage, hwc]
  have hd : ∀ l t, R l t → r t l := by
    rintro _ _ ⟨k, rfl, rfl⟩
    exact (hc _ _).mpr (Nat.lt_succ_self k)
  have hn : ¬ WellFounded (flip (Rewrites R)) := by
    intro hw
    refine (wellFounded_iff_isEmpty_descending_chain.mp hw).elim ⟨c, fun k => ?_⟩
    have h : R (c k) (c (k + 1)) := ⟨k, rfl, rfl⟩
    simpa only [flip] using Rewrites.of_rule h
  exact ⟨r, inferInstance, hm, hs, ht, hc,
    fun hw => hn (wellFounded_rewrites_of_wellFounded hw hm ht hd),
    hd, fun h => hn (wellFounded_rewrites_of_isSimplification h r hm ht hs hd), hn⟩
