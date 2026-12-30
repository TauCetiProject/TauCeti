/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CoordinateRing
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation

/-!
# Strong approximation for unipotent groups

Let `R` be a Dedekind domain with fraction field `K`. An affine group over `K` whose underlying
scheme is an affine space has strong approximation with respect to the infinite places and any set
of finite places: its points over a `K`-algebra `A` are the families of elements of `A`, and `K` is
dense in the finite adeles. The group law plays no role, and the affine space may have infinite
dimension.

In characteristic zero the exponential map identifies a unipotent group with its Lie algebra, so
this applies to every unipotent group `N`. In particular `N` has class number one:
`N(𝔸_{K,f}) = N(K) U` for every open subgroup `U` of `N(𝔸_{K,f})`, by
`TauCeti.AdelicPoints.HasStrongApproximation.exists_finiteDiagonal_mul_eq`, and the class set
`N(K)\N(𝔸_{K,f})/U` is a point, by
`TauCeti.AdelicPoints.HasStrongApproximation.subsingleton_doubleCosetQuotient`.

In characteristic `p` the statement for unipotent groups fails. Over `K = 𝔽_p(t)` the constant group
`ℤ/p` is unipotent and has `p` rational points, which are not dense in its infinite group of finite
adelic points.

## Main results

* `TauCeti.AdelicPoints.hasStrongApproximation_of_algEquiv_mvPolynomial`: strong approximation for a
  group whose coordinate ring is a polynomial ring.
* `TauCeti.unipotentCommHopfAlgProperty.hasStrongApproximation`: strong approximation for unipotent
  groups in characteristic zero.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Corollary 2.5, p. 13. The proof there is by dévissage to the additive group.
-/

public section

open IsDedekindDomain WithConv

namespace TauCeti

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- **Strong approximation for affine spaces.** If the coordinate ring of an affine group `G` over
the fraction field `K` of a Dedekind domain is a polynomial ring, in any number of variables, then
`G` has strong approximation with respect to the infinite places and any set of finite places. -/
theorem AdelicPoints.hasStrongApproximation_of_algEquiv_mvPolynomial {K H σ : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing H] [HopfAlgebra K H]
    (e : H ≃ₐ[K] MvPolynomial σ K) (S : Set (HeightOneSpectrum R)) :
    HasStrongApproximation R K H S := by
  refine .mono (hasStrongApproximation_empty_iff.2 ?_) S.empty_subset
  rw [finiteDiagonal_def]
  exact AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial e
    (FiniteAdeleRing.denseRange_algebraMap R K)

/-- **Strong approximation for unipotent groups.** A unipotent group over a field `K` of
characteristic zero, the fraction field of a Dedekind domain, has strong approximation with respect
to the infinite places and any set of finite places. The group need not be of finite type. -/
theorem unipotentCommHopfAlgProperty.hasStrongApproximation {K : Type*} [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] {H : Type*} [CommRing H] [HopfAlgebra K H]
    (hH : unipotentCommHopfAlgProperty K (_root_.CommHopfAlgCat.of K H))
    (S : Set (HeightOneSpectrum R)) : AdelicPoints.HasStrongApproximation R K H S :=
  AdelicPoints.hasStrongApproximation_of_algEquiv_mvPolynomial R
    (hH.expCoordinateAlgEquiv.trans
      (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis K _))) S

end TauCeti
