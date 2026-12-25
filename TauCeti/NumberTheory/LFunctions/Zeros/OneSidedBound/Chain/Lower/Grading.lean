/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space

/-!
# The grading of the lower spaces of the theta chain

The lower space `Y_j` of the theta chain has Gram matrix `lowerChainGram`: the identity on a
definite block `Fin (lowerChainDefiniteRank j)` and a string of length `lowerChainStringLength j`
whose middle vector has norm `-N`. By `lowerChainGram_def` this is exactly the graded Gram matrix
`gradedGram _ _ N` on the index type `LowerChainIndex j = Fin (lowerChainDefiniteRank j) ⊕
Fin (lowerChainStringLength j)`, so `Y_j` carries a grading (`Matrix.Grading`) with the definite
block as its basis and the string as its string, the identification being the identity.

This grading is the datum from which `Y_j` gets its adelic Bessel group `R` and Bessel measure
(`TauCeti.FramedHermitianSpace.besselGroup`): for `j = 0` the group is the `R_0` along which the
Poincaré map `𝒫` averages a Bessel period. The grade of an index is `0` on the definite block and
`lowerChainStringLength j - 1 - 2 a` on the string vector `e_a`, so the shift raises the grade and
cuts out the unipotent subgroup that supports the generic character.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.gradingY`: the grading of `Y_j` by its definite block and
  string, for a generic-character constant `c`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gradingY_indexEquiv`: the identification is the identity.
* `TauCeti.OneSidedBound.AdmissibleData.grade_gradingY_inl`,
  `TauCeti.OneSidedBound.AdmissibleData.grade_gradingY_inr`: the grade is `0` on the definite
  block and `lowerChainStringLength j - 1 - 2 a` on the string.

## References

`New.Data.gradingY` in `New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC). There a grading of a hermitian space bundles its generic-character constant
`genericConst`; here `Matrix.Grading` carries the constant `c` as a parameter, supplied by the
consumer, following Tau Ceti's convention of passing the chosen generator of the different as a
hypothesis (`apply_different_generator_mem_Icc`).
-/

public section

open Matrix NumberField NumberField.IsCMField

open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-- **The grading of the lower space `Y_j`** by its definite block `Fin (lowerChainDefiniteRank j)`
and its string of length `lowerChainStringLength j`, with middle norm `N` and generic-character
constant `c`. The identification of the index set of `Y_j` with the block and the string is the
identity, since `lowerChainGram` is by definition the graded Gram matrix on that index. -/
noncomputable def gradingY (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    Matrix.Grading (D.lowerChainSpace W j).gram
      (Fin (D.lowerChainDefiniteRank j)) (D.lowerChainStringLength j) (D.N : E) c where
  indexEquiv := Equiv.refl (D.LowerChainIndex j)
  gram_eq := by
    rw [D.gram_lowerChainSpace W j, D.lowerChainGram_def E j, Equiv.coe_refl,
      Matrix.submatrix_id_id]

/-- The identification of the index of `Y_j` with its definite block and string is the identity. -/
@[simp]
theorem gradingY_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.gradingY W j c).indexEquiv = Equiv.refl _ := (rfl)

/-- The grade is `0` on the definite block of `Y_j`. -/
@[simp]
theorem grade_gradingY_inl (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E)
    (i : Fin (D.lowerChainDefiniteRank j)) :
    (D.gradingY W j c).grade (.inl i) = 0 := by
  simp only [Matrix.Grading.grade_def, gradingY_indexEquiv, Equiv.coe_refl, Function.comp_apply,
    id_eq, gradedGrade_inl]

/-- The grade of the string vector `e_a` of `Y_j` is `lowerChainStringLength j - 1 - 2 a`. -/
@[simp]
theorem grade_gradingY_inr (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E)
    (a : Fin (D.lowerChainStringLength j)) :
    (D.gradingY W j c).grade (.inr a) = (D.lowerChainStringLength j : ℤ) - 1 - 2 * a := by
  simp only [Matrix.Grading.grade_def, gradingY_indexEquiv, Equiv.coe_refl, Function.comp_apply,
    id_eq, gradedGrade_inr]

end TauCeti.OneSidedBound.AdmissibleData
