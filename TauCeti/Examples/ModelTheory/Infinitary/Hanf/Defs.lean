/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.Hanf.Defs
import TauCeti.Examples.ModelTheory.ModelExistence.Finiteness

/-!
# Regression examples: Hanf numbers of single sentences

The Hanf predicates count nonempty models only, and these checks distinguish that convention from
one counting all models.

* `∀x ⊥` has Hanf number `0`: it has no nonempty model, so every cardinal is a Hanf bound. Over the
  empty language, counting its empty model would give `1` instead.
* Over the empty language, "there are exactly two elements" has Hanf number `3 = succ 2`: its
  nonempty models all have cardinality `2`, which is attained. So `2` is not a Hanf bound, and `3`
  is one, since there is no model of cardinality at least `3`.
-/

universe w

open FirstOrder FirstOrder.Language Cardinal TauCeti.FinitenessPresentation

-- `∀x ⊥` has Hanf number `0`.
example {L : Language} : (hanfNumber ((⊥ : L.BoundedFormulaω Empty 1).all) : Cardinal.{w}) = 0 :=
  le_antisymm (hanfNumber_le_iff.2 (isHanfBound_of_forall_lt fun M _ _ hφ => by
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all,
      BoundedFormulaInf.realize_bot] at hφ
    exact (hφ (Classical.arbitrary M)).elim)) bot_le

-- "There are exactly two elements" has Hanf number `3`.
example : (hanfNumber (exactCard 2).toOmega : Cardinal.{w}) = 3 := by
  have hφ (M : Type w) [Language.empty.Structure M] :
      SentenceInf.Realize (exactCard 2).toOmega M ↔ 2 ≤ #M ∧ #M < 2 + 1 := by
    rw [BoundedFormula.toOmega, Sentence.realize_toInf, realize_exactCard_iff]
    norm_cast
  let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
  have hB : #(ULift.{w} Bool) = 2 := by simp
  have hB3 : #(ULift.{w} Bool) < 2 + 1 := by
    rw [hB]
    exact_mod_cast Nat.lt_succ_self 2
  have hsucc : Order.succ (2 : Cardinal.{w}) = 2 + 1 := by
    exact_mod_cast Cardinal.succ_natCast.{w} 2
  have hmax (M : Type w) [Language.empty.Structure M]
      (hM : SentenceInf.Realize (exactCard 2).toOmega M) : #M ≤ 2 :=
    Order.lt_succ_iff.1 (hsucc ▸ ((hφ M).1 hM).2)
  rw [hanfNumber_eq_succ (κ := 2) ⟨ULift.{w} Bool, inferInstance, inferInstance,
    (hφ _).2 ⟨hB.ge, hB3⟩, hB.ge⟩ fun M _ _ hM => hmax M hM, hsucc]
  exact_mod_cast (show (2 : ℕ) + 1 = 3 from rfl)
