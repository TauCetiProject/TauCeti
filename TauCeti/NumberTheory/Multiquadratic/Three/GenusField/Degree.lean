/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.NumberTheory.Multiquadratic.Three.GenusField.Basic
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree
/-! # Relative degree of the narrow genus field of `ℚ(√3)` -/
public section
namespace TauCeti.Multiquadratic
variable (hd : Squarefree (3 : ℤ))
/-- The prime-discriminant compositum for `3` has relative degree two. -/
instance isQuadraticExtension_candidateGenusField_three_over_base :
    Algebra.IsQuadraticExtension (candidateGenusFieldBase hd) (candidateGenusField hd) where
  finrank_eq_two' := by
    rw [finrank_candidateGenusField_over_candidateGenusFieldBase, genusPrimeDiscriminants_three]
    norm_num
end TauCeti.Multiquadratic
