/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# Second-order random fields

`IsSecondOrderField` requires square integrability at each index. Under a finite measure,
the covariance kernel of such a field is positive semidefinite by
`IsSecondOrderField.posSemidef_covariance`,
using `ProbabilityTheory.posSemidef_covariance` on finite restrictions.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω]

/-- A real field `Z` is second order under `P` if every coordinate `Z t` lies in `L²(P)`. -/
def IsSecondOrderField (Z : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t, MemLp (Z t) 2 P

-- Not @[simp]: keep `IsSecondOrderField` hypotheses and goals in predicate form.
/-- A field is second order exactly when each coordinate lies in `L²(P)`. -/
theorem isSecondOrderField_iff {Z : T → Ω → ℝ} {P : Measure Ω} :
    IsSecondOrderField Z P ↔ ∀ t, MemLp (Z t) 2 P :=
  Iff.rfl

/-- Each coordinate of a second-order field belongs to `L²(P)`. -/
theorem IsSecondOrderField.memLp {Z : T → Ω → ℝ} {P : Measure Ω}
    (hZ : IsSecondOrderField Z P) (t : T) : MemLp (Z t) 2 P :=
  isSecondOrderField_iff.mp hZ t

/-- Two second-order fields on `T` and `T'` combine into a second-order field on `T ⊕ T'`. -/
theorem IsSecondOrderField.sumElim {T' : Type*} {Z : T → Ω → ℝ} {Z' : T' → Ω → ℝ}
    {P : Measure Ω} (hZ : IsSecondOrderField Z P) (hZ' : IsSecondOrderField Z' P) :
    IsSecondOrderField (Sum.elim Z Z') P :=
  isSecondOrderField_iff.2 fun t ↦ by
    cases t
    exacts [hZ.memLp _, hZ'.memLp _]

/-- Over a finite measure `P`, the covariance kernel of a second-order field `Z` is symmetric
and positive semidefinite, even for an infinite index type. See M. N. M. van Lieshout,
*Theory of Spatial Statistics: A Concise Introduction*, Chapman and Hall/CRC, 2019,
Proposition 2.1, p. 12. -/
theorem IsSecondOrderField.posSemidef_covariance {P : Measure Ω} [IsFiniteMeasure P]
    {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P) :
    (Matrix.of fun s t ↦ cov[Z s, Z t; P]).PosSemidef := by
  refine Matrix.posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  have hs : ∀ i : s, MemLp (Z i) 2 P := fun i ↦ hZ.memLp i
  exact ProbabilityTheory.posSemidef_covariance hs

end TauCeti
