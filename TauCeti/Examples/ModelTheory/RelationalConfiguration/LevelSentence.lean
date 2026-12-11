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
  obtain ⟨-, -, hback⟩ := (@BFEquiv.one realPredicates _ ℕ ℕ emptyCode.toStructure d.toStructure
    0 Fin.elim0 Fin.elim0).1 (bfEquivSetoid_apply.1 h)
  refine (ext fun a => ?_).symm
  obtain ⟨R, v, rfl⟩ := exists_eq_atom a
  obtain ⟨u, hu⟩ := hback v
  have hR := @SameAtomicType.rel_iff realPredicates 1 ℕ ℕ emptyCode.toStructure d.toStructure _ _ _
    hu 1 R id
  have hv : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) v : Fin 1 → ℕ) = ![v] := by
    ext i
    fin_cases i
    rfl
  rw [Function.comp_id, Function.comp_id, hv, toStructure_relMap, toStructure_relMap,
    eval_emptyCode, Bool.false_eq_true, false_iff, Bool.not_eq_true] at hR
  rw [eval_emptyCode, hR]

/-- **Level classes need not be sentence cuts.** With uncountably many relation symbols, the
level-one back-and-forth class of `emptyCode` is not the model class of any `L_{ω₁ω}` sentence. -/
theorem not_exists_modelsOf_eq_setOf_bfEquivSetoid_one :
    ¬ ∃ θ : realPredicates.Sentenceω,
      modelsOf θ = {d | bfEquivSetoid realPredicates ℕ (1 : Ordinal.{o}) emptyCode d} := by
  rintro ⟨θ, hθ⟩
  rw [setOf_bfEquivSetoid_one_emptyCode] at hθ
  exact modelsOf_ne_singleton not_countable_relations θ emptyCode hθ

end TauCeti.LevelSentenceExample
