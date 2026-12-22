/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Thickening

import TauCeti.RingTheory.LocalRing.HilbertSamuel

/-!
# Local ring regularity from exceptional thickenings

If `E` is an exceptional curve of the first kind over a ring `R`, the length over `R` of the
global functions on `nE` is `(n + 1).choose 2` times the length of the global functions on `E`
(`IsExceptionalCurveOfFirstKind.length_cohomology_zero_trivial_thickening`).

When `R` is Noetherian local and the thickenings compute the quotients by the powers of its
maximal ideal, this length formula gives the Hilbert–Samuel function of a regular surface point.
Consequently `R` is regular of dimension two
(`IsExceptionalCurveOfFirstKind.isRegularLocalRing_and_ringKrullDim_eq_two_of_quotient_equiv`).

## References

* The Stacks Project, [Lemmas 54.16.3](https://stacks.math.columbia.edu/tag/0C2K)
  and [54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from
  [QPainleve's completed local ring calculation](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/CompletedStalk.lean)
  (Apache-2.0), using lengths in place of dimensions over a ground field.
-/

public section

open CategoryTheory IsLocalRing AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {X : Scheme.{u}} {I : X.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
include hE

/-- If the quotients of a Noetherian local base ring by powers of its maximal ideal are the
modules of global functions on the corresponding thickenings of an exceptional curve, then the
base ring is regular of dimension two. -/
theorem isRegularLocalRing_and_ringKrullDim_eq_two_of_quotient_equiv
    [IsLocalRing R] [IsNoetherianRing R]
    (e : ∀ n : ℕ, (R ⧸ maximalIdeal R ^ (n + 1)) ≃ₗ[R]
      Cohomology (InvertibleSheaf.trivial (I ^ (n + 1)).subscheme).obj 0) :
    IsRegularLocalRing R ∧ ringKrullDim R = 2 := by
  have hweight : Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1 := by
    have h := (e 0).length_eq
    rw [zero_add, pow_one, pow_one, Ideal.length_quotient_eq_one] at h
    exact h.symm
  refine isRegularLocalRing_and_ringKrullDim_eq_two_of_localQuotientHilbertSamuel fun n ↦ ?_
  rw [Ideal.localQuotientHilbertSamuel_bot, (e n).length_eq,
    hE.length_cohomology_zero_trivial_thickening R, hweight, mul_one]

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
