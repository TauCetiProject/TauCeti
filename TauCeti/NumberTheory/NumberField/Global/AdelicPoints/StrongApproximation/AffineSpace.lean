/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic

/-!
# Strong approximation for affine spaces

Let `R` be a Dedekind domain with fraction field `K`. An affine group over `K` whose underlying
scheme is an affine space has strong approximation with respect to the infinite places and any set
of finite places: its points over a `K`-algebra `A` are the families of elements of `A`, and `K` is
dense in the finite adeles. The group law plays no role, and the affine space may have infinite
dimension.

## Main results

* `TauCeti.AdelicPoints.hasStrongApproximation_of_algEquiv_mvPolynomial`: strong approximation for a
  group whose coordinate ring is a polynomial ring.
-/

public section

open IsDedekindDomain

namespace TauCeti.AdelicPoints

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- **Strong approximation for affine spaces.** If the coordinate ring of an affine group `G` over
the fraction field `K` of a Dedekind domain is a polynomial ring, in any number of variables, then
`G` has strong approximation with respect to the infinite places and any set of finite places. -/
theorem hasStrongApproximation_of_algEquiv_mvPolynomial {K H σ : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing H] [HopfAlgebra K H]
    (e : H ≃ₐ[K] MvPolynomial σ K) (S : Set (HeightOneSpectrum R)) :
    HasStrongApproximation R K H S := by
  refine .mono (hasStrongApproximation_empty_iff.2 ?_) S.empty_subset
  rw [finiteDiagonal_def]
  exact AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial e
    (FiniteAdeleRing.denseRange_algebraMap R K)

end TauCeti.AdelicPoints
