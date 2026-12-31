/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence degrees of Laurent rings and of group algebras of lattices

Over a domain `R`, the Laurent ring `TauCeti.LaurentRing R K` is a localization of the polynomial
ring `MvPolynomial K R`, so it is algebraic over it and has the same transcendence degree over `R`,
the number of variables (`TauCeti.LaurentRing.trdeg_eq`). A basis of a finitely generated
torsion-free abelian group `G` identifies the group algebra `R[G]` with a Laurent ring, so the
transcendence degree of `R[G]` over `R` is the rank of `G`
(`TauCeti.AddMonoidAlgebra.trdeg_eq_finrank`).

Over a field these numbers are also the Krull dimensions
(`TauCeti.LaurentRing.ringKrullDim_eq_natCard`, `TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank`),
but the Krull dimension over a domain `R` also depends on `R`. The transcendence degree bounds the
number of algebraically independent elements.

## Main results

* `TauCeti.LaurentRing.trdeg_eq`: the transcendence degree of a Laurent ring over a domain is the
  number of variables.
* `TauCeti.AddMonoidAlgebra.trdeg_eq_finrank`: the transcendence degree over a domain of the group
  algebra of a finitely generated torsion-free abelian group is its rank.
-/

public section

open Cardinal Module

universe u v

namespace TauCeti

/-- The Laurent ring in the variables `K` over a domain `R` has transcendence degree the
cardinality of `K` over `R`. -/
@[simp]
theorem LaurentRing.trdeg_eq (R : Type u) (K : Type v) [CommRing R] [IsDomain R] :
    Algebra.trdeg R (LaurentRing R K) = lift.{u} #K := by
  have hM : Submonoid.closure (Set.range (MvPolynomial.X : K → MvPolynomial K R)) ≤
      nonZeroDivisors (MvPolynomial K R) :=
    Submonoid.closure_le.2 (Set.range_subset_iff.2 fun i ↦
      mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i))
  have : FaithfulSMul (MvPolynomial K R) (LaurentRing R K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hM)
  have : Algebra.IsAlgebraic (MvPolynomial K R) (LaurentRing R K) :=
    IsLocalization.isAlgebraic _ (Submonoid.closure (Set.range MvPolynomial.X))
  rw [← trdeg_eq_of_isAlgebraic_top (S := MvPolynomial K R), MvPolynomial.trdeg_of_isDomain]

/-- The group algebra `R[G]` of a finitely generated torsion-free abelian group `G` over a domain
`R` has transcendence degree the rank of `G` over `R`. -/
@[simp]
theorem AddMonoidAlgebra.trdeg_eq_finrank (R G : Type*) [CommRing R] [IsDomain R] [AddCommGroup G]
    [IsTorsionFree ℤ G] [Module.Finite ℤ G] :
    Algebra.trdeg R (AddMonoidAlgebra R G) = finrank ℤ G := by
  have h := (AddMonoidAlgebra.domCongr R R (finBasis ℤ G).repr.toAddEquiv).lift_trdeg_eq
  rw [LaurentRing.trdeg_eq] at h
  simpa using h

end TauCeti
