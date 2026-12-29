/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.RingTheory.Ideal.Operations

/-!
# Coprime representatives of points of the projective line

Let `R` be a commutative ring with fraction field `K`. A *coprime representative* of a point of
the projective line `ℙ¹(K) = ℙ(K²)` is a pair `(a, b)` of coprime elements of `R` whose image in
`K²` represents the point. The coordinates of a coprime pair generate the unit ideal, so two
coprime representatives of the same point differ by a unit of `R`
(`Projectivization.mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top`). When `R` is a Bézout
domain, for instance a principal ideal domain, every point has a coprime representative: clear the
denominators of any representative and divide by the gcd of its coordinates.

Over `ℤ` these are the reduced fractions `a / b`, and they are how the cusps of congruence
subgroups of `GL₂(R)` are parametrised.

## Main results

* `IsCoprime.algebraMap_comp_ne_zero`: a coprime pair stays nonzero in `K²`.
* `Projectivization.mk_algebraMap_comp_eq_mk_iff_of_isCoprime`: two coprime representatives
  define the same point exactly when they differ by a unit of `R`.
* `Projectivization.exists_isCoprime_mk_algebraMap_comp_eq`: over a Bézout domain every point of
  `ℙ¹(K)` has a coprime representative.
-/

public section

open scoped LinearAlgebra.Projectivization

/-- A coprime pair stays nonzero under an algebra map to a nontrivial semiring. -/
theorem IsCoprime.algebraMap_comp_ne_zero {R K : Type*} [CommSemiring R] [Semiring K]
    [Nontrivial K] [Algebra R K] {y : Fin 2 → R} (hy : IsCoprime (y 0) (y 1)) :
    algebraMap R K ∘ y ≠ 0 :=
  TauCeti.algebraMap_comp_ne_zero_of_span_range_eq_top
    ((Ideal.span_range_fin_two_eq_top_iff y).2 hy)

namespace Projectivization

/-- **Coprime representatives are unique up to a unit.** Two coprime pairs over `R` define the
same point of `ℙ¹(K)` exactly when they differ by a unit of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff_of_isCoprime {R K : Type*} [CommSemiring R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {y y' : Fin 2 → R} (hy : IsCoprime (y 0) (y 1))
    (hy' : IsCoprime (y' 0) (y' 1)) :
    mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero =
        mk K (algebraMap R K ∘ y') hy'.algebraMap_comp_ne_zero ↔
      ∃ u : Rˣ, u • y' = y :=
  mk_algebraMap_comp_eq_mk_iff_of_span_range_eq_top ((Ideal.span_range_fin_two_eq_top_iff y).2 hy)
    ((Ideal.span_range_fin_two_eq_top_iff y').2 hy')

/-- **Coprime representatives over a Bézout domain.** Every point of `ℙ¹(K)` is represented by the
image of a coprime pair over `R`: clear the denominators of a representative and divide by the gcd
of its coordinates. -/
theorem exists_isCoprime_mk_algebraMap_comp_eq (R : Type*) {K : Type*} [CommRing R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P : ℙ K (Fin 2 → K)) :
    ∃ (y : Fin 2 → R) (hy : IsCoprime (y 0) (y 1)),
      mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero = P := by
  classical
  have := IsDomain.of_faithfulSMul R K
  let := IsBezout.toGCDDomain R
  obtain ⟨z, -, rfl⟩ := exists_mk_algebraMap_comp_eq R P
  obtain ⟨a, b, ha, hb, hab⟩ := extract_gcd (z 0) (z 1)
  have hab : IsCoprime (![a, b] 0) (![a, b] 1) := (gcd_isUnit_iff a b).mp hab
  generalize gcd (z 0) (z 1) = g at ha hb
  refine ⟨![a, b], hab, ((mk_eq_mk_iff' ..).2 ⟨algebraMap R K g, funext fun i ↦ ?_⟩).symm⟩
  fin_cases i <;> simp [ha, hb]

end Projectivization
