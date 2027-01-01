/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Character
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic

/-!
# The real character spaces of a dynamic parabolic and its Levi

Let `λ` be a cocharacter of an affine group scheme over a commutative ring `R`, with dynamic
parabolic `P = P(λ)` and dynamic Levi `M = Z(λ)`. Restriction identifies the characters of `P` with
those of `M` (`BialgHom.parabolicCharacterEquivLevi`), so the inclusion `M → P` induces an
isomorphism of the real vector spaces `a_M = Hom_ℤ(X*_R(M), ℝ)` and `a_P = Hom_ℤ(X*_R(P), ℝ)`. Its
inverse is induced by the limit morphism `P → M`. It is the identification under which `a_P` may be
defined through the Levi subgroup, as in Arthur's introduction.

## Main declarations

* `BialgHom.leviRealCharacterSpaceEquiv`: the isomorphism `a_M ≃ a_P`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 23.
-/

public section

noncomputable section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- **The isomorphism `a_M ≃ a_P`** for the dynamic Levi subgroup `M = Z(λ)` of the dynamic
parabolic `P = P(λ)`. It is induced by the inclusion `M → P`, and its inverse by the limit morphism
`P → M`. -/
def leviRealCharacterSpaceEquiv :
    RealCharacterSpace R (H ⧸ (leviDefiningHopfIdeal l).toIdeal) ≃ₗ[ℝ]
      RealCharacterSpace R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) :=
  LinearEquiv.ofLinearMap
    (RealCharacterSpace.map (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom)
    (RealCharacterSpace.map (parabolicLimitToLeviCoordinateMap l).hom)
    (LinearMap.ext fun a ↦ RealCharacterSpace.ext fun χ ↦ by
      rw [LinearMap.comp_apply, RealCharacterSpace.map_apply, RealCharacterSpace.map_apply,
        mapGroupLike_parabolicLimitToLeviCoordinateMap_quotientMapOfLe, LinearMap.id_apply])
    (LinearMap.ext fun a ↦ RealCharacterSpace.ext fun χ ↦ by
      rw [LinearMap.comp_apply, RealCharacterSpace.map_apply, RealCharacterSpace.map_apply,
        mapGroupLike_quotientMapOfLe_parabolicLimitToLeviCoordinateMap, LinearMap.id_apply])

/-- The isomorphism `a_M ≃ a_P` is the map induced by the inclusion `M → P`. -/
theorem leviRealCharacterSpaceEquiv_apply
    (a : RealCharacterSpace R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :
    l.leviRealCharacterSpaceEquiv a =
      RealCharacterSpace.map (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom a :=
  (rfl)

/-- The inverse isomorphism `a_P ≃ a_M` is the map induced by the limit morphism `P → M`. -/
theorem leviRealCharacterSpaceEquiv_symm_apply
    (a : RealCharacterSpace R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    l.leviRealCharacterSpaceEquiv.symm a =
      RealCharacterSpace.map (parabolicLimitToLeviCoordinateMap l).hom a :=
  (rfl)

/-- The image in `a_P` of `a ∈ a_M` pairs with a character of `P` as `a` pairs with its restriction
to `M`. -/
@[simp]
theorem leviRealCharacterSpaceEquiv_apply_apply
    (a : RealCharacterSpace R (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
    (χ : GroupLike R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    l.leviRealCharacterSpaceEquiv a χ = a (l.parabolicCharacterEquivLevi χ) := by
  rw [leviRealCharacterSpaceEquiv_apply, RealCharacterSpace.map_apply,
    parabolicCharacterEquivLevi_apply]

/-- The image in `a_M` of `a ∈ a_P` pairs with a character of `M` as `a` pairs with its extension
to `P`. -/
@[simp]
theorem leviRealCharacterSpaceEquiv_symm_apply_apply
    (a : RealCharacterSpace R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))
    (χ : GroupLike R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :
    l.leviRealCharacterSpaceEquiv.symm a χ = a (l.parabolicCharacterEquivLevi.symm χ) := by
  rw [leviRealCharacterSpaceEquiv_symm_apply, RealCharacterSpace.map_apply,
    parabolicCharacterEquivLevi_symm_apply]

end BialgHom
