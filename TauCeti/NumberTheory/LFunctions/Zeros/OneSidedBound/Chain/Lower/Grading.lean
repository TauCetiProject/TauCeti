/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel

/-!
# The grading of the lower spaces of the theta chain

The lower space `Y_j` of the theta chain has the Gram matrix `lowerChainGram`: the identity on a
definite block `X_j` and a string of length `m - 1 - j`. This file presents `Y_j` as a **graded
hermitian space** (`Matrix.Grading`): its basis splits into the definite block `X_j`, of grade
`0`, and the string. This presentation is what the unfolding of the chain of theta lifts rests on:
it gives the Bessel (Fourier–Jacobi) subgroup `R_j` of `Y_j`
(`TauCeti.FramedHermitianSpace.besselGroup`) along which one pair of lifts is unfolded, and the
string from which the string map and the constant term are built.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGrading`: the grading of `Y_j`, presenting its
  basis as the definite block `X_j` (grade `0`) and the string of length `m - 1 - j`. The generic
  character constant `c` is a parameter.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGrading`: the grade of an index of `Y_j` is
  `TauCeti.gradedGrade`, `0` on `X_j` and `m - 1 - j - 1 - 2a` on the `a`-th string vector.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq_top`: from the penultimate
  stage on (`m - 1 ≤ j`), where the string of `Y_j` is empty, the Bessel subgroup of `Y_j` is the
  whole adelic unitary group.

## References

Follows `New.Data.gradingY` and `New.Data.lastGrading` in
`New/UpperBound/Seesaw/EdgePairEvaluation.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC). There the grading carries the constant `c_Y = -(j M δ_E)⁻¹`; here
the constant is left as a parameter, since the different generator `δ_E` is not yet available.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/EdgePairEvaluation.lean
-/

public section

open Matrix NumberField TauCeti
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-- **The grading of `Y_j`**: the lower space `Y_j` of the theta chain, presented as its definite
block `X_j` (of grade `0`) and a string of length `m - 1 - j`, under which its Gram matrix is the
graded Gram matrix. The constant `c` of the generic character is a parameter. -/
noncomputable def lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainSpace W j).gram.Grading (Fin (D.lowerChainDefiniteRank j))
      (D.lowerChainStringLength j) (D.N : E) c where
  indexEquiv := Equiv.refl _
  gram_eq := by
    simp only [D.gram_lowerChainSpace W j, D.lowerChainGram_def E j, Equiv.coe_refl,
      Matrix.submatrix_id_id]

@[simp]
theorem lowerChainGrading_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGrading W j c).indexEquiv = Equiv.refl _ :=
  (rfl)

/-- The grade of an index of `Y_j` is `TauCeti.gradedGrade`: `0` on the definite block and
`m - 1 - j - 1 - 2a` on the `a`-th string vector. -/
theorem grade_lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGrading W j c).grade =
      gradedGrade (Fin (D.lowerChainDefiniteRank j)) (D.lowerChainStringLength j) := by
  rw [Matrix.Grading.grade_def, lowerChainGrading_indexEquiv, Equiv.coe_refl, Function.comp_id]

/-- **From the penultimate stage on the Bessel subgroup is everything.** For `m - 1 ≤ j` the string
of `Y_j` is empty, so the Bessel subgroup `R_j` of `Y_j` is the whole adelic unitary group. -/
theorem besselGroup_lowerChainGrading_eq_top (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (c : E) (hj : m - 1 ≤ j) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) = ⊤ := by
  have hlen : D.lowerChainStringLength j = 0 := D.lowerChainStringLength_eq_zero_iff.mpr hj
  rw [Subgroup.eq_top_iff']
  intro g
  rw [FramedHermitianSpace.mem_besselGroup_iff]
  refine ⟨mem_gradedBesselGroup_iff.mpr ?_, mem_gradedBesselGroup_iff.mpr ?_⟩ <;>
    exact fun _ b ↦ absurd b.isLt (by omega)

end TauCeti.OneSidedBound.AdmissibleData
