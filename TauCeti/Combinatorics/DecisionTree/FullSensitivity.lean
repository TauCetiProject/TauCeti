/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Basic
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
* `sensitivityAt_orFn_false`: the OR function on `n` variables has sensitivity `n` at the input
  with all variables `false`; `sensitivity_orFn`, `blockSensitivity_orFn`, `certComplexity_orFn`
  and `decisionTreeDepth_orFn` give the four measures of OR.
* `sensitivityAt_andFn_true`: the AND function on `n` variables has sensitivity `n` at the input
  with all variables `true`; `sensitivity_andFn`, `blockSensitivity_andFn`,
  `certComplexity_andFn` and `decisionTreeDepth_andFn` give the four measures of AND.

* `sensitivityAt_parityFn`: parity has full sensitivity at every input, so its four
  measures also equal `n`.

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

/-- Every bit is sensitive at every input of the parity function. -/
@[simp]
theorem sensitivityAt_parityFn (x : Fin n → Bool) :
    sensitivityAt (parityFn n) x = n :=
  sensitivityAt_eq_iff_forall_bitFlip_ne.2 fun i ↦ by
    rw [parityFn_bitFlip]
    cases parityFn n x <;> decide

/-- The parity function on `n` variables has sensitivity `n`. -/
@[simp]
theorem sensitivity_parityFn : sensitivity (parityFn n) = n :=
  sensitivity_eq_of_sensitivityAt_eq (sensitivityAt_parityFn (fun _ ↦ false))

/-- The parity function on `n` variables has block sensitivity `n`. -/
@[simp]
theorem blockSensitivity_parityFn : blockSensitivity (parityFn n) = n :=
  blockSensitivity_eq_of_sensitivityAt_eq (sensitivityAt_parityFn (fun _ ↦ false))

/-- The parity function on `n` variables has certificate complexity `n`. -/
@[simp]
theorem certComplexity_parityFn : certComplexity (parityFn n) = n :=
  certComplexity_eq_of_sensitivityAt_eq (sensitivityAt_parityFn (fun _ ↦ false))

/-- The parity function on `n` variables has decision tree depth `n`. -/
@[simp]
theorem decisionTreeDepth_parityFn : decisionTreeDepth (parityFn n) = n :=
  decisionTreeDepth_eq_of_sensitivityAt_eq (sensitivityAt_parityFn (fun _ ↦ false))

end TauCeti
