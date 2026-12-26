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
definite block and a string of length `m - 1 - j`. For `j < m` the definite block is the upper
space `X_j`; for `j ≥ m` it is the whole basis of `Y_j`, and the string is empty. This file presents
`Y_j` as a **graded hermitian space** (`Matrix.Grading`): its basis splits into the definite block,
of grade `0`, and the string. This presentation is what the unfolding of the chain of theta lifts
rests on: it gives the Bessel (Fourier–Jacobi) subgroup `R_j` of `Y_j`
(`TauCeti.FramedHermitianSpace.besselGroup`) along which one pair of lifts is unfolded, and the
string from which the string map and the constant term are built.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGrading`: the grading of `Y_j`, presenting its
  basis as the definite block (grade `0`) and the string of length `m - 1 - j`. The constant `c` of
  the generic character is an arbitrary parameter.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGrading`: the grade of an index of `Y_j` is
  `TauCeti.gradedGrade`, `0` on the definite block and `m - 1 - j - 1 - 2a` on the `a`-th
  string vector.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq`: the Bessel subgroup of
  `Y_j` does not depend on the constant `c` of the grading.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq_top_of_le`: from the
  penultimate stage on (`m - 1 ≤ j`), where the string of `Y_j` is empty, the Bessel subgroup of
  `Y_j` is the whole adelic unitary group.

## References

Follows `New.Data.gradingY` and `New.Data.lastGrading` in
`New/UpperBound/Seesaw/EdgePairEvaluation.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC). There the gradings carry fixed constants: `gradingY`, for
`j ≤ m - 1`, has `c_Y = -(W.j * M * δ_E)⁻¹`, the same for all stages, where `W.j` is the purely
imaginary element of the Weil data `W`, `M = p₀ * p₁` is the product of the two auxiliary primes and
`δ_E` is a purely imaginary generator of the different of `E` (such generators exist by
`TauCeti.OneSidedBound.Parameters.exists_differentIdeal_hostField_eq_span`); `lastGrading`, for
`Y_m`, has the constant `1`. Here `c` is an arbitrary parameter, since neither the identity of Gram
matrices nor the Bessel subgroup depends on it (`besselGroup_lowerChainGrading_eq`).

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
block (of grade `0`) and a string of length `m - 1 - j`, under which its Gram matrix is the graded
Gram matrix. The block is the upper space `X_j` for `j < m`, and the whole basis of `Y_j`, with an
empty string, for `j ≥ m`.

The constant `c` of the generic character is arbitrary. The gradings used in the chain are the case
`c = c_Y` for `j ≤ m - 1` and `c = 1` for `Y_m` (see the references of this file); statements that
need `c ≠ 0` or `star c = c` have to assume it. -/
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
@[simp]
theorem grade_lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGrading W j c).grade =
      gradedGrade (Fin (D.lowerChainDefiniteRank j)) (D.lowerChainStringLength j) := by
  rw [Matrix.Grading.grade_def, lowerChainGrading_indexEquiv, Equiv.coe_refl, Function.comp_id]

/-- **The Bessel subgroup `R_j` of `Y_j` does not depend on the constant `c` of the grading**: the
gradings at two constants share the identity identification, and the Bessel subgroup sees the
grading only through it (`TauCeti.FramedHermitianSpace.besselGroup_congr`). -/
theorem besselGroup_lowerChainGrading_eq (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c c' : E) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) =
      (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c') :=
  (D.lowerChainSpace W j).besselGroup_congr (D.lowerChainGrading W j c)
    (D.lowerChainGrading W j c')
    (by rw [lowerChainGrading_indexEquiv, lowerChainGrading_indexEquiv])

/-- **From the penultimate stage on the Bessel subgroup is everything.** For `m - 1 ≤ j` the string
of `Y_j` is empty, so the Bessel subgroup `R_j` of `Y_j` is the whole adelic unitary group. -/
theorem besselGroup_lowerChainGrading_eq_top_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (c : E) (hj : m - 1 ≤ j) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) = ⊤ :=
  (D.lowerChainSpace W j).besselGroup_eq_top_of_eq_zero _
    (D.lowerChainStringLength_eq_zero_iff.mpr hj)

end TauCeti.OneSidedBound.AdmissibleData
