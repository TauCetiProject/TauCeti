/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Infinitary.Hanf.Defs

/-!
# Regression examples: Hanf numbers of single sentences

The Hanf predicates count nonempty models only, and these checks distinguish that convention from
one counting all models.

* `∀x ⊥` has Hanf number `0`: its only model is empty, so every cardinal is a Hanf bound.
* Over the empty language, "there are exactly two elements" has Hanf number `3`. Here `2` is not a
  Hanf bound, since there is a model of cardinality `2` and none arbitrarily large, and `3` is one,
  since there is no model of cardinality at least `3`.
-/

universe w

open FirstOrder FirstOrder.Language Cardinal

-- `∀x ⊥` has Hanf number `0`.
example {L : Language} : (hanfNumber ((⊥ : L.BoundedFormulaω Empty 1).all) : Cardinal.{w}) = 0 := by
  refine le_antisymm (hanfNumber_le_iff.2 ?_) bot_le
  rw [isHanfBound_iff]
  rintro ⟨M, _, ⟨m⟩, hφ, -⟩
  simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all,
    BoundedFormulaInf.realize_bot] at hφ
  exact (hφ m).elim

-- "There are exactly two elements" has Hanf number `3`.
example :
    let φ : Language.empty.Sentenceω :=
      (Sentence.cardGe Language.empty 2 ⊓ (Sentence.cardGe Language.empty 3).not).toInf
    (hanfNumber φ : Cardinal.{w}) = 3 := by
  intro φ
  have hφ (M : Type w) [Language.empty.Structure M] :
      SentenceInf.Realize φ M ↔ 2 ≤ #M ∧ ¬ 3 ≤ #M := by
    simp [φ]
  have hnot : ¬ HasArbLargeModels.{0, 0, w} φ := by
    rw [hasArbLargeModels_iff]
    intro h
    obtain ⟨M, _, hM, h3⟩ := h 3
    exact ((hφ M).1 hM).2 h3
  refine le_antisymm (hanfNumber_le_iff.2 ?_) ?_
  · rw [isHanfBound_iff]
    rintro ⟨M, _, -, hM, h3⟩
    exact (((hφ M).1 hM).2 h3).elim
  · have h2 : (2 : Cardinal.{w}) < hanfNumber φ := by
      rw [lt_hanfNumber_iff, isHanfBound_iff]
      intro h
      let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
      have hB : #(ULift.{w} Bool) = 2 := by simp
      refine hnot (h ⟨ULift.{w} Bool, inferInstance, inferInstance, (hφ _).2 ⟨hB.ge, ?_⟩, hB.ge⟩)
      rw [hB, not_le]
      exact_mod_cast (show (2 : ℕ) < 3 by decide)
    have h3 := Order.succ_le_of_lt h2
    rw [show (2 : Cardinal.{w}) = ((2 : ℕ) : Cardinal.{w}) from rfl, Cardinal.succ_natCast] at h3
    exact_mod_cast h3
