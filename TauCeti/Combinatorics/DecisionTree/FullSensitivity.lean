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
* `sensitivityAt_eq_iff_forall_bitFlip_ne`: the sensitivity at `x` is `n` if and only if each
  bit flip at `x` changes the value of `f`.
* `orFn` and `andFn`: the OR and the AND functions on `n` variables.
* `sensitivityAt_orFn_false`: the OR function on `n` variables has sensitivity `n` at the input
  with all variables `false`; `sensitivity_orFn`, `blockSensitivity_orFn`, `certComplexity_orFn`
  and `decisionTreeDepth_orFn` give the four measures of OR.
* `sensitivityAt_andFn_true`: the AND function on `n` variables has sensitivity `n` at the input
  with all variables `true`; `sensitivity_andFn`, `blockSensitivity_andFn`,
  `certComplexity_andFn` and `decisionTreeDepth_andFn` give the four measures of AND.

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

/-- The sensitivity of `f` at `x` is `n` if and only if each bit flip at `x` changes the value
of `f`. -/
theorem sensitivityAt_eq_iff_forall_bitFlip_ne :
    sensitivityAt f x = n ↔ ∀ i, f (bitFlip i x) ≠ f x := by
  simpa [sensitivityAt_eq_card] using
    card_filter_eq_iff (s := univ) (p := fun i => f (flipBlock x {i}) ≠ f x)

variable (n) in
/-- The OR function on `n` variables: its value is `true` if and only if some variable is
`true`. -/
def orFn (x : Fin n → Bool) : Bool :=
  decide (∃ i, x i = true)

/-- The value of `orFn n` at `x` is `true` if and only if some variable is `true`. -/
@[simp]
theorem orFn_eq_true_iff : orFn n x = true ↔ ∃ i, x i = true :=
  decide_eq_true_iff

variable (n) in
/-- The AND function on `n` variables: its value is `true` if and only if each variable is
`true`. -/
def andFn (x : Fin n → Bool) : Bool :=
  decide (∀ i, x i = true)

/-- The value of `andFn n` at `x` is `true` if and only if each variable is `true`. -/
@[simp]
theorem andFn_eq_true_iff : andFn n x = true ↔ ∀ i, x i = true :=
  decide_eq_true_iff

/-- The OR function on `n` variables has sensitivity `n` at the input with all variables
`false`. -/
theorem sensitivityAt_orFn_false : sensitivityAt (orFn n) (fun _ => false) = n :=
  sensitivityAt_eq_iff_forall_bitFlip_ne.2 fun i h => by
    have hi : orFn n (bitFlip i fun _ => false) = true :=
      orFn_eq_true_iff.2 ⟨i, by simp [bitFlip_apply_self]⟩
    simp [h] at hi

/-- The OR function on `n` variables has sensitivity `n`. -/
@[simp]
theorem sensitivity_orFn : sensitivity (orFn n) = n :=
  sensitivity_eq_of_sensitivityAt_eq sensitivityAt_orFn_false

/-- The OR function on `n` variables has block sensitivity `n`. -/
@[simp]
theorem blockSensitivity_orFn : blockSensitivity (orFn n) = n :=
  blockSensitivity_eq_of_sensitivityAt_eq sensitivityAt_orFn_false

/-- The OR function on `n` variables has certificate complexity `n`. -/
@[simp]
theorem certComplexity_orFn : certComplexity (orFn n) = n :=
  certComplexity_eq_of_sensitivityAt_eq sensitivityAt_orFn_false

/-- The OR function on `n` variables has decision tree depth `n`. -/
@[simp]
theorem decisionTreeDepth_orFn : decisionTreeDepth (orFn n) = n :=
  decisionTreeDepth_eq_of_sensitivityAt_eq sensitivityAt_orFn_false

/-- The AND function on `n` variables has sensitivity `n` at the input with all variables
`true`. -/
theorem sensitivityAt_andFn_true : sensitivityAt (andFn n) (fun _ => true) = n :=
  sensitivityAt_eq_iff_forall_bitFlip_ne.2 fun i h => by
    have hi : andFn n (bitFlip i fun _ => true) = true := by simp [h]
    simpa [bitFlip_apply_self] using andFn_eq_true_iff.1 hi i

/-- The AND function on `n` variables has sensitivity `n`. -/
@[simp]
theorem sensitivity_andFn : sensitivity (andFn n) = n :=
  sensitivity_eq_of_sensitivityAt_eq sensitivityAt_andFn_true

/-- The AND function on `n` variables has block sensitivity `n`. -/
@[simp]
theorem blockSensitivity_andFn : blockSensitivity (andFn n) = n :=
  blockSensitivity_eq_of_sensitivityAt_eq sensitivityAt_andFn_true

/-- The AND function on `n` variables has certificate complexity `n`. -/
@[simp]
theorem certComplexity_andFn : certComplexity (andFn n) = n :=
  certComplexity_eq_of_sensitivityAt_eq sensitivityAt_andFn_true

/-- The AND function on `n` variables has decision tree depth `n`. -/
@[simp]
theorem decisionTreeDepth_andFn : decisionTreeDepth (andFn n) = n :=
  decisionTreeDepth_eq_of_sensitivityAt_eq sensitivityAt_andFn_true

end TauCeti
