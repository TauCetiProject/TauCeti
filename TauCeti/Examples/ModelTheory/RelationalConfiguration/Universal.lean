/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.RelationalConfiguration.Universal

/-!
# Regression examples: the universal coding of continuous `S∞`-spaces

* For `ℕ` with the evaluation action and the singletons `S n = {n}`, the unary symbol of the code
  of `x` (arity `1`, with `Nat.unpair 1 = (0, 1)`) holds exactly at `x`; so the code of `1` holds
  at `1` and not at `0`.
* The binary symbol (arity `2`, with `Nat.unpair 2 = (1, 0)`) reads no entries: its value is the
  same at every pair.
* For `ℕ` with the evaluation action and for the logic action on the codes of a countable
  relational language, the hypotheses of the reduction hold, so their orbit relations, and in the
  second case isomorphism of codes, are Borel reducible to isomorphism of codes of the universal
  language; the logic action also embeds as a Borel set of codes.
-/

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration

-- With the singletons as basic sets, the unary symbol of the code of `x` holds exactly at `x`: a
-- permutation sends `a` to `0` and `x` into `{0}` only if `a = x`, and the transposition of `x`
-- and `0` does both when `a = x`.
example (x a : ℕ) :
    (universalCode (fun n : ℕ => ({n} : Set ℕ)) x).eval (atom default ![a]) = true ↔ a = x := by
  have h1 : (Nat.unpair 1).1 = 0 := by decide
  rw [eval_universalCode_atom_eq_true_iff, h1]
  constructor
  · rintro ⟨g, hg, hx⟩
    have ha : g a = 0 := by simpa using hg ⟨0, by decide⟩
    exact g.injective (ha.trans hx.symm)
  · rintro rfl
    refine ⟨Equiv.swap a 0, fun i => ?_, by simp [Equiv.Perm.smul_def]⟩
    have hi : (i : ℕ) = 0 := by have := i.isLt; revert this; decide +revert
    simp [hi]

-- In particular, for the transposition `g` of `0` and `1`, the code of `g 0 = 1` holds at `1` and
-- not at `0`.
example : (universalCode (fun n : ℕ => ({n} : Set ℕ)) (Equiv.swap 0 1 • 0)).eval
      (atom default ![1]) = true ∧
    (universalCode (fun n : ℕ => ({n} : Set ℕ)) (Equiv.swap 0 1 • 0)).eval
      (atom default ![0]) = false := by
  have h1 : (Nat.unpair 1).1 = 0 := by decide
  refine ⟨(eval_universalCode_atom_eq_true_iff _ _ _).2
    ⟨Equiv.swap 1 0, fun i => ?_, by simp [Equiv.Perm.smul_def, h1]⟩, ?_⟩
  · have hi : (i : ℕ) = 0 := by have := i.isLt; revert this; decide +revert
    simp [hi]
  · rw [Bool.eq_false_iff, ne_eq, eval_universalCode_atom_eq_true_iff, h1]
    rintro ⟨g, hg, hx⟩
    have ha : g 0 = 0 := by simpa using hg ⟨0, by decide⟩
    have h10 : g 1 = 0 := by simpa [Equiv.Perm.smul_def] using hx
    exact absurd (g.injective (ha.trans h10.symm)) (by decide)

-- The binary symbol reads the nullary pair `(n, k) = (1, 0)`, so its value does not depend on the
-- entries.
example {X : Type*} [MulAction (Equiv.Perm ℕ) X] (S : ℕ → Set X) (x : X) (b c : Fin 2 → ℕ) :
    (universalCode S x).eval (atom default b) = (universalCode S x).eval (atom default c) := by
  have h0 : (Nat.unpair 2).2 = 0 := by rw [show 2 = Nat.pair 1 0 by rfl, Nat.unpair_pair]
  rw [Bool.eq_iff_iff, eval_universalCode_atom_eq_true_iff, eval_universalCode_atom_eq_true_iff]
  refine exists_congr fun g => and_congr_left' ⟨fun _ i => ?_, fun _ i => ?_⟩ <;>
    exact absurd i.isLt (by omega)

-- `ℕ` with the evaluation action: its orbit relation (a single orbit) is Borel reducible to
-- isomorphism of codes of the universal language.
example : (MulAction.orbitRel (Equiv.Perm ℕ) ℕ).BorelReducible (isoSetoid universalLanguage ℕ) :=
  borelReducible_orbitRel_isoSetoid_universalLanguage

-- The logic action on the codes of a countable relational language: isomorphism of codes is Borel
-- reducible to isomorphism of codes of the universal language, and the coding space embeds
-- equivariantly onto an isomorphism invariant Borel set of codes.
example {L : Language.{0, 0}} [L.IsRelational] [∀ n, Countable (L.Relations n)] :
    (isoSetoid L ℕ).BorelReducible (isoSetoid universalLanguage ℕ) := by
  rw [isoSetoid_eq_orbitRel]
  exact borelReducible_orbitRel_isoSetoid_universalLanguage

example {L : Language.{0, 0}} [∀ n, Countable (L.Relations n)] :
    ∃ S : ℕ → Set (RelationalConfiguration L ℕ),
      MeasurableSet (Set.range (universalCode S)) ∧
        IsomorphismInvariant (Set.range (universalCode S)) := by
  obtain ⟨S, hS⟩ := exists_measurableEmbedding_universalCode (X := RelationalConfiguration L ℕ)
  exact ⟨S, hS.measurableSet_range, isomorphismInvariant_range _⟩
