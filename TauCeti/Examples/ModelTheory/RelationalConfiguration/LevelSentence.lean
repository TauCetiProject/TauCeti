/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.ModelTheory.RelationalConfiguration.AnalyticPC
public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth

/-!
# Examples: a back-and-forth class that is not a sentence cut

With countably many relation symbols, every back-and-forth class `{d | bfEquivSetoid L V α c d}`
at a countable level `α` on a countable carrier is the model class of a single `L_{ω₁ω}` sentence
(`TauCeti.RelationalConfiguration.modelsOf_scottSentenceAtLevel`). The countability of the
language cannot be dropped.

Take unary predicates `P_r`, one for each real number `r`, and the code `emptyCode` on `ℕ` in which
every `P_r` is empty. Its level-one class is the single code `emptyCode`: a code `d` in that class
matches each of its elements with an element of `emptyCode` of the same atomic type, so no element
of `d` satisfies any `P_r` (`setOf_bfEquivSetoid_one_emptyCode`). But a sentence mentions only
countably many of the `P_r`, so its model class is never a single code
(`TauCeti.RelationalConfiguration.modelsOf_ne_singleton`). Hence no sentence has the level-one
class of `emptyCode` as its model class (`not_exists_modelsOf_eq_setOf_bfEquivSetoid_one`).
-/

public section

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration TauCeti.AnalyticPCExample

namespace TauCeti.LevelSentenceExample

universe o

/-- The level-one back-and-forth class of the empty code is the empty code alone: an element
satisfying some `P_r` has no partner in `emptyCode` of the same atomic type. -/
theorem setOf_bfEquivSetoid_one_emptyCode :
    {d | bfEquivSetoid realPredicates ℕ (1 : Ordinal.{o}) emptyCode d} = {emptyCode} := by
  ext d
  refine ⟨fun h => ?_, fun h => h ▸ (bfEquivSetoid realPredicates ℕ 1).refl emptyCode⟩
  simp only [Set.mem_ofPred_eq, bfEquivSetoid_apply, BFEquiv.one, sameAtomicType_iff] at h
  obtain ⟨-, -, hback⟩ := h
  refine (ext fun a => ?_).symm
  obtain ⟨R, v, rfl⟩ := Atom.exists_eq_atom_of_unary a
  obtain ⟨u, -, hu⟩ := hback v
  have hR := hu R id
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) ![], Matrix.Fin.snoc_vecEmpty] at hR
  simpa [toStructure_relMap] using hR.symm

/-- **Level classes need not be sentence cuts.** With uncountably many relation symbols, the
level-one back-and-forth class of `emptyCode` is not the model class of any `L_{ω₁ω}` sentence. -/
theorem not_exists_modelsOf_eq_setOf_bfEquivSetoid_one :
    ¬ ∃ θ : realPredicates.Sentenceω,
      modelsOf θ = {d | bfEquivSetoid realPredicates ℕ (1 : Ordinal.{o}) emptyCode d} := by
  rintro ⟨θ, hθ⟩
  rw [setOf_bfEquivSetoid_one_emptyCode] at hθ
  exact modelsOf_ne_singleton not_countable_relations θ emptyCode hθ

end TauCeti.LevelSentenceExample
