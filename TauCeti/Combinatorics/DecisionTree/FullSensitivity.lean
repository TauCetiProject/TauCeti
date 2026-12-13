/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecisionTree.Sensitivity

/-!
# Boolean functions with an input of full sensitivity

Let `f : (Fin n → Bool) → Bool` be a Boolean function on `n` variables. If some input `x` has
sensitivity `n`, then the chain `s(f) ≤ bs(f) ≤ C(f) ≤ D(f) ≤ n` starts at `n`, so all four
measures equal `n`.

## Main statements

* `sensitivity_eq_of_sensitivityAt_eq`, `blockSensitivity_eq_of_sensitivityAt_eq`,
  `certComplexity_eq_of_sensitivityAt_eq`, `decisionTreeDepth_eq_of_sensitivityAt_eq`: an input
  of sensitivity `n` forces `s(f) = bs(f) = C(f) = D(f) = n`.
* `sensitivityAt_or_false`: the OR function on `n` variables has sensitivity `n` at the input
  with all variables `false`; `sensitivity_or`, `blockSensitivity_or`, `certComplexity_or` and
  `decisionTreeDepth_or` give the four measures of OR.
* `sensitivityAt_and_true`: the AND function on `n` variables has sensitivity `n` at the input
  with all variables `true`; `sensitivity_and`, `blockSensitivity_and`, `certComplexity_and` and
  `decisionTreeDepth_and` give the four measures of AND.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21-43.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}

/-- If some input has sensitivity `n`, then the sensitivity of `f` is `n`. -/
theorem sensitivity_eq_of_sensitivityAt_eq (hx : sensitivityAt f x = n) :
    sensitivity f = n :=
  (sensitivity_le f).antisymm <| hx.ge.trans (sensitivityAt_le_sensitivity f x)

/-- If some input has sensitivity `n`, then the block sensitivity of `f` is `n`. -/
theorem blockSensitivity_eq_of_sensitivityAt_eq (hx : sensitivityAt f x = n) :
    blockSensitivity f = n :=
  (blockSensitivity_le f).antisymm <|
    (sensitivity_eq_of_sensitivityAt_eq hx).ge.trans (sensitivity_le_blockSensitivity f)

/-- If some input has sensitivity `n`, then the certificate complexity of `f` is `n`. -/
theorem certComplexity_eq_of_sensitivityAt_eq (hx : sensitivityAt f x = n) :
    certComplexity f = n :=
  (certComplexity_le f).antisymm <|
    (blockSensitivity_eq_of_sensitivityAt_eq hx).ge.trans (blockSensitivity_le_certComplexity f)

/-- If some input has sensitivity `n`, then the decision tree depth of `f` is `n`. -/
theorem decisionTreeDepth_eq_of_sensitivityAt_eq (hx : sensitivityAt f x = n) :
    decisionTreeDepth f = n :=
  (decisionTreeDepth_le f).antisymm <|
    (certComplexity_eq_of_sensitivityAt_eq hx).ge.trans (certComplexity_le_decisionTreeDepth f)

/-- The OR function on `n` variables has sensitivity `n` at the input with all variables
`false`. -/
theorem sensitivityAt_or_false :
    sensitivityAt (fun x : Fin n → Bool => decide (∃ i, x i = true)) (fun _ => false) = n := by
  rw [sensitivityAt_eq_card, filter_true_of_mem, card_univ, Fintype.card_fin]
  intro i _
  have hi : bitFlip i (fun _ : Fin n => false) i = true := by simp [bitFlip_apply_self]
  simpa [flipBlock_singleton] using ⟨i, hi⟩

/-- The OR function on `n` variables has sensitivity `n`. -/
theorem sensitivity_or : sensitivity (fun x : Fin n → Bool => decide (∃ i, x i = true)) = n :=
  sensitivity_eq_of_sensitivityAt_eq sensitivityAt_or_false

/-- The OR function on `n` variables has block sensitivity `n`. -/
theorem blockSensitivity_or :
    blockSensitivity (fun x : Fin n → Bool => decide (∃ i, x i = true)) = n :=
  blockSensitivity_eq_of_sensitivityAt_eq sensitivityAt_or_false

/-- The OR function on `n` variables has certificate complexity `n`. -/
theorem certComplexity_or :
    certComplexity (fun x : Fin n → Bool => decide (∃ i, x i = true)) = n :=
  certComplexity_eq_of_sensitivityAt_eq sensitivityAt_or_false

/-- The OR function on `n` variables has decision tree depth `n`. -/
theorem decisionTreeDepth_or :
    decisionTreeDepth (fun x : Fin n → Bool => decide (∃ i, x i = true)) = n :=
  decisionTreeDepth_eq_of_sensitivityAt_eq sensitivityAt_or_false

/-- The AND function on `n` variables has sensitivity `n` at the input with all variables
`true`. -/
theorem sensitivityAt_and_true :
    sensitivityAt (fun x : Fin n → Bool => decide (∀ i, x i = true)) (fun _ => true) = n := by
  rw [sensitivityAt_eq_card, filter_true_of_mem, card_univ, Fintype.card_fin]
  intro i _
  have hi : bitFlip i (fun _ : Fin n => true) i = false := by simp [bitFlip_apply_self]
  simpa [flipBlock_singleton] using ⟨i, hi⟩

/-- The AND function on `n` variables has sensitivity `n`. -/
theorem sensitivity_and : sensitivity (fun x : Fin n → Bool => decide (∀ i, x i = true)) = n :=
  sensitivity_eq_of_sensitivityAt_eq sensitivityAt_and_true

/-- The AND function on `n` variables has block sensitivity `n`. -/
theorem blockSensitivity_and :
    blockSensitivity (fun x : Fin n → Bool => decide (∀ i, x i = true)) = n :=
  blockSensitivity_eq_of_sensitivityAt_eq sensitivityAt_and_true

/-- The AND function on `n` variables has certificate complexity `n`. -/
theorem certComplexity_and :
    certComplexity (fun x : Fin n → Bool => decide (∀ i, x i = true)) = n :=
  certComplexity_eq_of_sensitivityAt_eq sensitivityAt_and_true

/-- The AND function on `n` variables has decision tree depth `n`. -/
theorem decisionTreeDepth_and :
    decisionTreeDepth (fun x : Fin n → Bool => decide (∀ i, x i = true)) = n :=
  decisionTreeDepth_eq_of_sensitivityAt_eq sensitivityAt_and_true

end TauCeti
