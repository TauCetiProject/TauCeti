/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# Degree and Abel sum of the formal cover divisor

Using `WeilDivisor.pointDifference`, this file defines `WeilDivisor.coverDivisor`.
The divisor comes from the proof of Lemma 3.1, p. 5, of the OpenAI preprint *Modularity of
elliptic curves over imaginary quadratic fields* (October 2026).

This file computes the degree via `WeilDivisor.degree` and the Abel sum via
`Finsupp.linearCombination`, and pushes the divisor forward along maps commuting with negation.
When `n • R = S`, the vanishing of the degree and the Abel sum supplies the hypotheses of
Abel’s criterion for principality on a genus-one curve with a chosen origin. The divisor has
zero coefficient at the origin, so the resulting function can be normalized to have value
`1` there; this file proves only the formal identities.
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

variable {G : Type*}

/-- The formal cover divisor `(S) - (-S) - n(R) + n(-R)` on a type of points with negation. -/
noncomputable def coverDivisor [Neg G] (n : ℤ) (R S : G) : WeilDivisor G :=
  pointDifference S (-S) - n • pointDifference R (-R)

/-- The cover divisor as a difference of point differences. -/
theorem coverDivisor_eq_sub [Neg G] (n : ℤ) (R S : G) :
    coverDivisor n R S = pointDifference S (-S) - n • pointDifference R (-R) := by
  rw [coverDivisor]

/-- Pushing the formal cover divisor forward along a map commuting with the negation of `R` and
of `S` gives the cover divisor of the image points. -/
theorem pushforward_coverDivisor {H : Type*} [Neg G] [Neg H] (f : G → H) (n : ℤ) {R S : G}
    (hR : f (-R) = -f R) (hS : f (-S) = -f S) :
    pushforward f (coverDivisor n R S) = coverDivisor n (f R) (f S) := by
  simp only [coverDivisor_eq_sub, map_sub, map_zsmul, pushforward_pointDifference, hR, hS]

/-- The formal cover divisor has unweighted degree zero. -/
@[simp]
theorem degree_coverDivisor [Neg G] (n : ℤ) (R S : G) : degree (coverDivisor n R S) = 0 := by
  rw [coverDivisor_eq_sub, map_sub, map_zsmul]
  simp only [degree_pointDifference, smul_zero, sub_zero]

/-- The Abel sum (the sum of points with their integer coefficients) of `coverDivisor n R S`
is `2 • S - 2 • (n • R)`. -/
@[simp]
theorem linearCombination_coverDivisor [AddCommGroup G] (n : ℤ) (R S : G) :
    Finsupp.linearCombination ℤ (id : G → G) (coverDivisor n R S) =
      (2 : ℤ) • S - (2 : ℤ) • (n • R) := by
  rw [coverDivisor_eq_sub, map_sub, map_zsmul]
  simp only [linearCombination_pointDifference, sub_neg_eq_add, ← two_zsmul]
  rw [smul_comm n (2 : ℤ)]

/-- The Abel sum of `coverDivisor n R S` vanishes when `n • R = S`. -/
theorem linearCombination_coverDivisor_eq_zero_of_smul_eq [AddCommGroup G] (n : ℤ) (R : G)
    {S : G} (h : n • R = S) :
    Finsupp.linearCombination ℤ (id : G → G) (coverDivisor n R S) = 0 := by
  rw [linearCombination_coverDivisor, h, sub_self]

end TauCeti.AlgebraicGeometry.WeilDivisor
