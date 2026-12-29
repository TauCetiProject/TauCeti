/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism
import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic

/-!
# Cartier operator check on the affine line `𝔸¹`

Over a commutative ring `A` of prime characteristic `p`, on the affine line `A[x] = MvPolynomial
Unit A`, the exact one-form `dx` has zero cohomology class (`[dx] = 0`, hence Cartier image `0`),
while `[x ^ (p - 1) • dx]` is the image of `dx` under the inverse Cartier operator and is the
`(0, {()})` basis vector of `mvPolynomialCohomologyBasis p A Unit` (hence has Cartier image `dx`
and is nonzero whenever `A` is nontrivial).

## Main results

* `TauCeti.Examples.CartierAffineLine.class_dx_eq_zero`: `[dx] = 0` in `H(Ω•_{A[x]/A})`.
* `TauCeti.Examples.CartierAffineLine.repr_class_pow_sub_one_dx`: the Cartier coordinate of
  `[x ^ (p - 1) • dx]` in `mvPolynomialCohomologyBasis p A Unit` is `Finsupp.single (0, {()}) 1`.
* `TauCeti.Examples.CartierAffineLine.class_pow_sub_one_dx_ne_zero`: `[x ^ (p - 1) • dx] ≠ 0` when
  `A` is nontrivial.
-/

public section

open KaehlerDifferential MvPolynomial TauCeti.KaehlerDeRham

namespace TauCeti.Examples.CartierAffineLine

/-- On `𝔸¹_A = Spec A[x]`, `dx` is exact, so its de Rham cohomology class (and hence its Cartier
image) is zero. -/
theorem class_dx_eq_zero (A : Type*) [CommRing A] :
    Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial Unit A)).boundaries.asIdeal
      ⟨ExteriorAlgebra.ι (MvPolynomial Unit A) (D A (MvPolynomial Unit A) (X ())),
        (IsDGAlgebra.mem_cycles _).mpr (by rw [← extDeriv_algebraMap, extDeriv_extDeriv])⟩ = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, IsDGAlgebra.mem_boundaries]
  exact ⟨algebraMap _ _ (X ()), extDeriv_algebraMap (R := A) (X ())⟩

section CharP

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p]

/-- On `𝔸¹_A`, `[x ^ (p - 1) • dx]` is the `(0, {()})` basis vector of the Cartier isomorphism
`mvPolynomialCohomologyBasis p A Unit`, so its Cartier image is `dx`. -/
theorem repr_class_pow_sub_one_dx :
    (mvPolynomialCohomologyBasis p A Unit).repr
      (Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial Unit A)).boundaries.asIdeal
        ⟨(X () ^ (p - 1) : MvPolynomial Unit A) •
            ExteriorAlgebra.ι (MvPolynomial Unit A) (D A (MvPolynomial Unit A) (X ())),
          pow_smul_ι_D_mem_cycles (R := A) (X ()) (p - 1)⟩) =
      Finsupp.single (0, {()}) (1 : A) := by
  have h : Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial Unit A)).boundaries.asIdeal
        ⟨(X () ^ (p - 1) : MvPolynomial Unit A) •
            ExteriorAlgebra.ι (MvPolynomial Unit A) (D A (MvPolynomial Unit A) (X ())),
          pow_smul_ι_D_mem_cycles (R := A) (X ()) (p - 1)⟩ =
      mvPolynomialCohomologyBasis p A Unit (0, {()}) := by
    rw [mvPolynomialCohomologyBasis_apply, ← mvPolynomialFormBasis_apply,
      mvPolynomialFormBasis_eq_smul_prod]
    simp [inverseCartier_ι_D]
  rw [h, Module.Basis.repr_self]

/-- On `𝔸¹_A` over a nontrivial ring `A` of prime characteristic `p`, the cohomology class
`[x ^ (p - 1) • dx]` is nonzero. -/
theorem class_pow_sub_one_dx_ne_zero [Nontrivial A] :
    Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial Unit A)).boundaries.asIdeal
      ⟨(X () ^ (p - 1) : MvPolynomial Unit A) •
          ExteriorAlgebra.ι (MvPolynomial Unit A) (D A (MvPolynomial Unit A) (X ())),
        pow_smul_ι_D_mem_cycles (R := A) (X ()) (p - 1)⟩ ≠ 0 := by
  intro h0
  have h1 := repr_class_pow_sub_one_dx p A
  rw [h0, map_zero] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.mp h1.symm)

end CharP

end TauCeti.Examples.CartierAffineLine
