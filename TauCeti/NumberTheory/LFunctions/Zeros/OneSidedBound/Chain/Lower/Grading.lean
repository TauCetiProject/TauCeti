/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel

/-!
# Gradings of the lower spaces of the theta chain

The lower space `Y_k` of the theta chain carries the graded Gram matrix `lowerChainGram`: the
identity on a definite block `X_k` and a string of length `m - 1 - k` whose reversed pairs are
hyperbolic and whose middle vector, if any, has norm `-N` for the level prime `N`. This file
exhibits that presentation as a `Matrix.Grading` of `Y_k`, so that the graded-Bessel apparatus
(the Bessel subgroup `R_k`, the unipotent character `ψ_U`, the shift) applies to `Y_k`.

Since the Gram matrix of `Y_k` is literally a graded Gram matrix, the identification runs along
the identity, and the grading of `Y_k` is determined once the generic constant `c` of the grading
is fixed. That constant enters the shift, the string maps and the unipotent character; the Bessel
subgroup `R_k` does not depend on it (`besselGroup_lowerChainGrading_eq`). The constant is
therefore left as a parameter: the Poincaré map of the chain uses the grading at
`c_Y = -(W.j * M * δ_E)⁻¹`, the same for all `k`, with `W.j` the purely imaginary element of the
Weil data `W`, `M` the product of the two auxiliary primes `p₀`, `p₁`, and `δ_E` a purely
imaginary generator of the different of `E`.

From the penultimate stage on the string is empty, so `Y_k` is the standard definite space and its
Bessel subgroup is the whole unitary group.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGrading`: the grading of `Y_k` by its definite
  block and its string, for a generic constant `c`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGrading_inl`,
  `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGrading_inr`: the grade is `0` on the
  definite block and `m - 1 - k - 1 - 2a` on the string vector `e_a`.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq`: the Bessel subgroup
  `R_k` does not depend on the constant `c` of the grading.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq_top_of_le`: from the
  penultimate stage on, the string is empty and the Bessel subgroup of `Y_k` is the whole adelic
  unitary group.

## References

The gradings follow `New.Data.gradingY` and `New.Data.lastGrading` in
`New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-- **The grading of the lower space `Y_k`** by its definite block `X_k` and its string of length
`m - 1 - k`, for a generic constant `c`: the identification is the identity, because the Gram
matrix of `Y_k` is the graded Gram matrix with middle parameter the level prime `N`. The constant
`c` enters the shift, the string maps and the unipotent character; the Bessel subgroup is
independent of it (`besselGroup_lowerChainGrading_eq`). -/
noncomputable def lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (k : ℕ) (c : E) :
    (D.lowerChainSpace W k).gram.Grading (Fin (D.lowerChainDefiniteRank k))
      (D.lowerChainStringLength k) (D.N : E) c where
  indexEquiv := Equiv.refl _
  gram_eq := by
    rw [gram_lowerChainSpace, lowerChainGram_def]
    simp

/-- The grading of `Y_k` identifies its index with the definite block and the string along the
identity. -/
@[simp] theorem lowerChainGrading_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (k : ℕ)
    (c : E) : (D.lowerChainGrading W k c).indexEquiv = Equiv.refl _ := (rfl)

/-- The grade of a vector of the definite block `X_k` of `Y_k` is `0`. -/
@[simp] theorem grade_lowerChainGrading_inl (W : WeilData (P.hostCMType (22 * D.e))) (k : ℕ)
    (c : E) (i : Fin (D.lowerChainDefiniteRank k)) :
    (D.lowerChainGrading W k c).grade (.inl i) = 0 := by
  simp [Matrix.Grading.grade_def]

/-- The grade of the string vector `e_a` of `Y_k` is `(m - 1 - k) - 1 - 2a`. -/
@[simp] theorem grade_lowerChainGrading_inr (W : WeilData (P.hostCMType (22 * D.e))) (k : ℕ)
    (c : E) (a : Fin (D.lowerChainStringLength k)) :
    (D.lowerChainGrading W k c).grade (.inr a) = (D.lowerChainStringLength k : ℤ) - 1 - 2 * a := by
  simp [Matrix.Grading.grade_def]

/-- **The Bessel subgroup `R_k` of `Y_k` does not depend on the constant `c` of the grading**: the
grading at two constants shares the identity identification, and the Bessel subgroup sees the
grading only through it (`FramedHermitianSpace.besselGroup_congr`). -/
theorem besselGroup_lowerChainGrading_eq (W : WeilData (P.hostCMType (22 * D.e))) (k : ℕ)
    (c c' : E) :
    (D.lowerChainSpace W k).besselGroup (D.lowerChainGrading W k c) =
      (D.lowerChainSpace W k).besselGroup (D.lowerChainGrading W k c') :=
  (D.lowerChainSpace W k).besselGroup_congr (D.lowerChainGrading W k c)
    (D.lowerChainGrading W k c')
    (by rw [lowerChainGrading_indexEquiv, lowerChainGrading_indexEquiv])

/-- **From the penultimate stage on, the Bessel subgroup of `Y_k` is the whole adelic unitary
group**: the string is empty, so the Bessel condition is vacuous
(`FramedHermitianSpace.besselGroup_eq_top`). -/
theorem besselGroup_lowerChainGrading_eq_top_of_le (W : WeilData (P.hostCMType (22 * D.e)))
    {k : ℕ} (hk : m - 1 ≤ k) (c : E) :
    (D.lowerChainSpace W k).besselGroup (D.lowerChainGrading W k c) = ⊤ :=
  (D.lowerChainSpace W k).besselGroup_eq_top (D.lowerChainGrading W k c)
    (D.lowerChainStringLength_eq_zero_iff.mpr hk)

end TauCeti.OneSidedBound.AdmissibleData
