/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Semidirect
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.AffineSpace

/-!
# Class numbers of parabolic subgroups

Let `R` be a Dedekind domain with fraction field `K` of characteristic zero, let `G` be an affine
group of finite type over `K` and let `λ : 𝔾ₘ → G` be a cocharacter. The dynamic parabolic subgroup
`P(λ)` is the semidirect product of the unipotent group `U(λ)` and the dynamic Levi subgroup
`Z(λ)`, the centralizer of `λ`. This file compares the class sets of `P(λ)` and `Z(λ)`.

For an open subgroup `U` of `P(λ)(𝔸_{K,f})`, the map of class sets

`Z(λ)(K)\Z(λ)(𝔸_{K,f})/(U ∩ Z(λ)(𝔸_{K,f})) → P(λ)(K)\P(λ)(𝔸_{K,f})/U`

is surjective. It is bijective when the projection `P(λ) → Z(λ)`, the limit at `0` of conjugation by
`λ`, carries `U` into itself. So the class set of `P(λ)` is finite when that of `Z(λ)` is.

For `G` connected reductive the groups `P(λ)` are the parabolic subgroups of `G`, but the results
here hold for every affine group of finite type. Characteristic zero is used only for the strong
approximation of `U(λ)`.

## Main results

* `TauCeti.AdelicPoints.ClassSet.map_leviToParabolic_surjective`: every double coset of
  `P(λ)(𝔸_{K,f})` meets the Levi subgroup.
* `TauCeti.AdelicPoints.ClassSet.map_leviToParabolic_bijective`: the class sets agree when the level
  is stable under the projection to the Levi subgroup.
* `TauCeti.AdelicPoints.finite_classSet_parabolic`: the class set of `P(λ)` is finite if that of
  `Z(λ)` is.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Proposition 2.7, p. 13, for semidirect products with a unipotent group.
-/

public section

open BialgHom IsDedekindDomain TauCeti.Cocharacter

universe u

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  (l : G →ₐc[K] LaurentPolynomial K)
  {U : Subgroup (FiniteAdelicPoints R K
    (CommHopfAlgCat.quotient (.of K G) (parabolicDefiningHopfIdeal l)))}
  {V : Subgroup (FiniteAdelicPoints R K
    (CommHopfAlgCat.quotient (.of K G) (leviDefiningHopfIdeal l)))}

/-- The kernel `U(λ)` of the projection `P(λ) → Z(λ)` has strong approximation. -/
private theorem hasStrongApproximation_kernelHopfIdeal_parabolicLimitToLevi :
    HasStrongApproximation R K (CommHopfAlgCat.quotient _
      (CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l))) ∅ := by
  have := HopfAlgebra.smooth_of_charZero K G
  exact (isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
    l).unipotent.hasStrongApproximation R ∅

/-- Every double coset in `P(λ)(K)\P(λ)(𝔸_{K,f})/U`, for `U` open, meets the dynamic Levi
subgroup `Z(λ)(𝔸_{K,f})`. -/
theorem ClassSet.map_leviToParabolic_surjective
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K
      (CommHopfAlgCat.quotient (.of K G) (parabolicDefiningHopfIdeal l)))))
    (hV : V ≤ U.comap (BialgHom.mapDomain (CommHopfAlgCat.quotientMapOfLe (.of K G)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom)) :
    Function.Surjective (ClassSet.map _ hV) :=
  map_surjective_of_leftInverse (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)
    (hasStrongApproximation_kernelHopfIdeal_parabolicLimitToLevi l) hU hV

/-- If the projection `P(λ) → Z(λ)` carries the open subgroup `U` of `P(λ)(𝔸_{K,f})` into `V`, and
`V ⊆ U`, then the class sets of `Z(λ)` at level `V` and of `P(λ)` at level `U` agree. -/
theorem ClassSet.map_leviToParabolic_bijective
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K
      (CommHopfAlgCat.quotient (.of K G) (parabolicDefiningHopfIdeal l)))))
    (hV : V ≤ U.comap (BialgHom.mapDomain (CommHopfAlgCat.quotientMapOfLe (.of K G)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom))
    (hUV : U ≤ V.comap (BialgHom.mapDomain (parabolicLimitToLeviCoordinateMap l).hom)) :
    Function.Bijective (ClassSet.map _ hV) :=
  map_bijective_of_leftInverse (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)
    (hasStrongApproximation_kernelHopfIdeal_parabolicLimitToLevi l) hU hV hUV

/-- **Finiteness of the class number passes from a Levi subgroup to its parabolic subgroup.** If the
class set of the dynamic Levi subgroup `Z(λ)` at level `U ∩ Z(λ)(𝔸_{K,f})` is finite, then so is
the class set of the dynamic parabolic subgroup `P(λ)` at the open level `U`. -/
theorem finite_classSet_parabolic
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K
      (CommHopfAlgCat.quotient (.of K G) (parabolicDefiningHopfIdeal l)))))
    [Finite (ClassSet (U.comap (BialgHom.mapDomain (CommHopfAlgCat.quotientMapOfLe (.of K G)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom)))] : Finite (ClassSet U) :=
  finite_classSet_of_leftInverse (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)
    (hasStrongApproximation_kernelHopfIdeal_parabolicLimitToLevi l) hU

end TauCeti.AdelicPoints
