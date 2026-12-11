/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective

/-!
# The dynamic Levi as the affine quotient of the dynamic parabolic

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group scheme, with dynamic parabolic `P(λ)`,
dynamic unipotent subgroup `U(λ)` and dynamic Levi subgroup `Z(λ)`. The limit morphism
`P(λ) → Z(λ)` has kernel `U(λ)` and the inclusion `Z(λ) ↪ P(λ)` as a section. This file reads that
split extension on coordinate algebras.

The functions on `P(λ)` invariant under translation by `U(λ)` are exactly the pullbacks of
functions on `Z(λ)` along the limit morphism, and restriction to `Z(λ)` maps the algebra of
invariants `O(P(λ))^{U(λ)}` isomorphically onto `O(Z(λ))`. So `Z(λ)` is a complement of `U(λ)` in
`P(λ)` in the coordinate form used for Levi complements: the composite
`O(P)^U → O(P) → O(P) ⧸ J` is bijective, where `J` cuts out `Z(λ)` in `P(λ)`.

These statements hold over every commutative base ring, with no smoothness, flatness or
finite-type hypothesis: the section makes the coordinate map of the limit morphism an effective
monomorphism of rings. They are the affine-quotient counterpart of the fppf quotient
`BialgHom.parabolicLeviFppfQuotientIso`.

## Main declarations

* `BialgHom.parabolicLimitToLeviCoordinateMap_injective`: the coordinate map of the limit
  morphism `P(λ) → Z(λ)` is injective.
* `BialgHom.coinvariants_unipotentDefiningHopfIdeal_map_parabolic`: the `U(λ)`-invariant functions
  on `P(λ)` are the pullbacks of functions on `Z(λ)`.
* `BialgHom.bijective_mkₐ_comp_val_coinvariants_unipotentDefiningHopfIdeal_map_parabolic`:
  restriction to `Z(λ)` is bijective on the `U(λ)`-invariant functions on `P(λ)`.
* `BialgHom.faithfullyFlat_parabolicLimitToLeviCoordinateMap`: over a field, the coordinate map
  of the limit morphism is faithfully flat.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Restricting to the dynamic Levi a function pulled back along the limit morphism
`P(λ) → Z(λ)` gives the function back: the Levi inclusion is a section of the limit morphism. -/
theorem quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply
    (l : H →ₐc[R] LaurentPolynomial R)
    (z : CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l)) :
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom
      ((parabolicLimitToLeviCoordinateMap l).hom z) = z := by
  rw [← _root_.CommHopfAlgCat.comp_apply, parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe,
    _root_.CommHopfAlgCat.id_apply]

/-- The coordinate map `O(Z(λ)) → O(P(λ))` of the limit morphism of the dynamic parabolic is
injective: the limit morphism has the Levi inclusion as a section. -/
theorem parabolicLimitToLeviCoordinateMap_injective (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Injective (parabolicLimitToLeviCoordinateMap l).hom :=
  Function.LeftInverse.injective (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)

/-- **The functions on `P(λ)` invariant under `U(λ)` are the pullbacks of functions on `Z(λ)`
along the limit morphism**, over every commutative base ring. -/
theorem coinvariants_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom).coinvariants =
      (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom.range := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact (parabolicLimitToLeviCoordinateMap l).coinvariants_kernelHopfIdeal_eq_range_of_leftInverse
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.toAlgHom.toRingHom
    (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)

/-- **The dynamic Levi is a complement of the dynamic unipotent subgroup in the dynamic
parabolic.** Restriction to `Z(λ)` maps the `U(λ)`-invariant functions on `P(λ)` bijectively onto
the functions on `Z(λ)`: with `J` the Hopf ideal of `Z(λ)` in `O(P(λ))`, the composite
`O(P(λ))^{U(λ)} → O(P(λ)) → O(P(λ)) ⧸ J` is bijective, over every commutative base ring. -/
theorem bijective_mkₐ_comp_val_coinvariants_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ R ((leviDefiningHopfIdeal l).map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom).toIdeal).comp
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom).coinvariants.val) := by
  -- A function on `P(λ)` lies in the ideal of `Z(λ)` exactly when its restriction vanishes.
  have hker : ((leviDefiningHopfIdeal l).map
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)).hom).toIdeal =
      RingHom.ker (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.toAlgHom.toRingHom := by
    ext x
    rw [HopfIdeal.mem_toIdeal, CommHopfAlgCat.hom_mkQuotient,
      ← CommHopfAlgCat.kerOfSurjective_quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l),
      HopfIdeal.mem_kerOfSurjective, RingHom.mem_ker]
    rfl
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact (Function.Bijective.of_comp_iff' (Ideal.quotEquivOfEq hker).bijective _).mp
    ((parabolicLimitToLeviCoordinateMap l)
      |>.bijective_mkₐ_comp_val_coinvariants_kernelHopfIdeal_of_leftInverse _
        (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l))

/-- Over a field, the coordinate map `O(Z(λ)) → O(P(λ))` of the limit morphism of the dynamic
parabolic is faithfully flat. -/
theorem faithfullyFlat_parabolicLimitToLeviCoordinateMap {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k) :
    (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (parabolicLimitToLeviCoordinateMap l).faithfullyFlat_of_injective
    (parabolicLimitToLeviCoordinateMap_injective l)

end BialgHom
