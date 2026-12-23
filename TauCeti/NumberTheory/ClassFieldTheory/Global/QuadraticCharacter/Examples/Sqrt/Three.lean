/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.NormCharacter
public import TauCeti.NumberTheory.Multiquadratic.Three.GenusField.Degree
import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Real.Basic
import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.InfinitePlace
import TauCeti.NumberTheory.Multiquadratic.Three.GenusField.Basic
/-! # Local signs in the narrow genus field of `ℚ(√3)`

For `ℚ(i, √3)/ℚ(√3)` the sign of `-1` is `-1` at both real places. -/
public section
open NumberField
namespace TauCeti.ClassFieldTheory
open Multiquadratic
variable (hd : Squarefree (3 : ℤ))
/-- The local sign of `-1` is negative at each real place. -/
theorem infiniteNormCharacter_neg_one_candidateGenusField_three
    (w : InfinitePlace (candidateGenusFieldBase hd)) :
    infiniteNormCharacter (candidateGenusFieldBase hd) (candidateGenusField hd) w (-1) = -1 := by
  have := isTotallyReal_candidateGenusFieldBase hd (by decide)
  have := isTotallyComplex_candidateGenusField_of_primeDiscriminantRadicand_neg hd
    ⟨-4, by simp⟩ (by norm_num [primeDiscriminantRadicand_neg_four])
  exact infiniteNormCharacter_neg_one_of_isTotallyComplex _ _ w (IsTotallyReal.isReal w)
end TauCeti.ClassFieldTheory
