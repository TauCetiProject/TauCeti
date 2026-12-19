/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.FormalDegree.Basic

/-!
# Checks for formal degrees

* *The circle.* For the normalized Haar measure on `AddCircle T`, the Fourier characters
  `x ↦ fourier n x` (the characters `z ↦ z ^ n` of `𝕋`) have formal degree `1`
  (`hasFormalDegree_fourierRep_one`, `formalDegree_fourierRep`): this is the compact-group
  statement `ContRepresentation.hasFormalDegree_haarProb_finrank` in dimension one. Doubling the
  measure halves the formal degree (`hasFormalDegree_fourierRep_two_smul`).
* *The real line.* For any Haar measure on `ℝ`, no unitary representation of `ℝ` on `ℂ` (a unitary
  character), continuous in the operator norm, has a formal degree, and its `formalDegree` is `0`
  (`not_hasFormalDegree_real`, `formalDegree_real_eq_zero`): `|⟪π(t) v, w⟫| = |v| |w|` is constant
  and `ℝ` has infinite Haar measure.
-/

public section

open MeasureTheory TauCeti ContRepresentation

namespace TauCeti.FormalDegreeExamples

section Circle

variable (T : ℝ) [Fact (0 < T)]

/-- The Fourier characters of the circle have formal degree `1` for normalized Haar measure. -/
theorem hasFormalDegree_fourierRep_one (n : ℤ) :
    HasFormalDegree (fourierRep T n) (haarProb (Multiplicative (AddCircle T))) 1 := by
  simpa using hasFormalDegree_haarProb_finrank (fourierRep T n) (continuous_fourierRep T n)
    (isUnitary_fourierRep T n) (isIrreducible_fourierRep T n)

/-- `formalDegree (fourierRep T n) (haarProb _) = 1`. -/
@[simp]
theorem formalDegree_fourierRep (n : ℤ) :
    formalDegree (fourierRep T n) (haarProb (Multiplicative (AddCircle T))) = 1 :=
  (hasFormalDegree_fourierRep_one T n).formalDegree_eq

/-- For twice the normalized Haar measure the Fourier characters have formal degree `1 / 2`. -/
theorem hasFormalDegree_fourierRep_two_smul (n : ℤ) :
    HasFormalDegree (fourierRep T n)
      (ENNReal.ofReal 2 • haarProb (Multiplicative (AddCircle T))) (1 / 2) :=
  (hasFormalDegree_fourierRep_one T n).smul_measure two_pos

end Circle

section Real

variable (μ : Measure (Multiplicative ℝ)) [μ.IsHaarMeasure]
  (π : ContRepresentation ℂ (Multiplicative ℝ) ℂ)

/-- No unitary character of `ℝ` has a formal degree for a Haar measure. -/
theorem not_hasFormalDegree_real (hπ : Continuous π) (hunitary : IsUnitary π) (d : ℝ) :
    ¬HasFormalDegree π μ d :=
  not_hasFormalDegree_of_noncompactSpace hπ hunitary d

/-- The formal degree of a unitary character of `ℝ` is `0`: there is none. -/
theorem formalDegree_real_eq_zero (hπ : Continuous π) (hunitary : IsUnitary π) :
    formalDegree π μ = 0 :=
  formalDegree_eq_zero (not_hasFormalDegree_real μ π hπ hunitary)

end Real

end TauCeti.FormalDegreeExamples
