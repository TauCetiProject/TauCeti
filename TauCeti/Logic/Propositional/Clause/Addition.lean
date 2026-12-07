/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Logic.Propositional.Clause.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Satisfiability-preserving clause addition

A clause can preserve satisfiability without being entailed. Suppose a literal `l` belongs to a
clause `C`, and the original clause set entails `C ∪ D.erase l.negate` whenever `D` contains
`l.negate`. A model either already satisfies `C`, or can be repaired by setting the variable
of `l` to its polarity. The repaired assignment still satisfies every original clause.

This semantic principle underlies blocked-clause elimination and resolution asymmetric
tautologies. It requires entailment of the clauses formed using the whole `C`, including `l`.

## References

* M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing Rules*, IJCAR (2012), Proposition 1.
* N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: Efficient Checking and Trimming
  Using Expressive Clausal Proofs*, SAT (2014), Section 2.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {C : Clause V}
  {l : Literal V} {τ : V → Bool}

/-- If `l ∈ C` and every clause `D` of `S` containing `l.negate` gives an entailed clause
`C ∪ D.erase l.negate`, a model of `S` either already models `insert C S` or becomes a model
of it after assigning the polarity of `l` to its variable. -/
theorem models_insert_or_models_update (hl : l ∈ C)
    (hR : ∀ D ∈ S, l.negate ∈ D → Entails S (C ∪ D.erase l.negate))
    (hτ : Models τ S) :
    Models τ (insert C S) ∨ Models (Function.update τ l.1 l.2) (insert C S) := by
  by_cases hC : Satisfies τ C
  · exact Or.inl (models_insert.mpr ⟨hC, hτ⟩)
  right
  refine models_insert.mpr ⟨satisfies_of_mem hl (by simp), ?_⟩
  have hlfalse : τ l.1 ≠ l.2 := fun h ↦ hC (satisfies_of_mem hl h)
  apply models_iff.mpr
  intro D hD
  have hwitness : ∃ k ∈ D, k ≠ l.negate ∧ τ k.1 = k.2 := by
    by_cases hn : l.negate ∈ D
    · have hs := (satisfies_union.mp ((hR D hD hn).satisfies hτ)).resolve_left hC
      obtain ⟨k, hk, hτk⟩ := satisfies_iff.mp hs
      exact ⟨k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hk).1, hτk⟩
    · obtain ⟨k, hk, hτk⟩ := satisfies_iff.mp (hτ.satisfies hD)
      exact ⟨k, hk, fun h ↦ hn (h ▸ hk), hτk⟩
  obtain ⟨k, hk, hkne, hτk⟩ := hwitness
  have hkv : k.1 ≠ l.1 := by
    intro hkv
    have hkb : k.2 = !l.2 := by
      rw [← hτk, hkv]
      exact Bool.eq_not_of_ne hlfalse
    exact hkne (Prod.ext (by simpa using hkv) (by simpa using hkb))
  exact satisfies_of_mem hk (by simpa [Function.update_apply, hkv] using hτk)

/-- Adding a clause whose pivot extensions are entailed preserves satisfiability. This need
not preserve the original models: a model may need its pivot variable reassigned. -/
theorem satisfiable_insert_iff_of_entails_union_erase (hl : l ∈ C)
    (hR : ∀ D ∈ S, l.negate ∈ D → Entails S (C ∪ D.erase l.negate)) :
    Satisfiable (insert C S) ↔ Satisfiable S := by
  constructor
  · intro h
    exact h.mono (Set.subset_insert C S)
  · intro h
    obtain ⟨τ, hτ⟩ := satisfiable_iff.mp h
    exact (models_insert_or_models_update hl hR hτ).elim
      Models.satisfiable Models.satisfiable

end TauCeti.Propositional
