/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.PointwiseQuotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel

/-!
# The dynamic Levi as an fppf quotient

For a cocharacter `λ` of an affine group scheme, the limit morphism on the dynamic
parabolic factors through the dynamic Levi. Its section is the Levi inclusion and its
scheme-theoretic kernel is the dynamic unipotent subgroup. Consequently the fppf
quotient `P(λ)/U(λ)` is represented by `Z(λ)`, compatibly with the limit projection.

These statements hold over an arbitrary commutative base ring, without smoothness,
reductivity or finite-type hypotheses, and retain the full subgroup scheme structures.
They supply the quotient interpretation of the dynamic Levi decomposition.

The comparison follows from the pointwise isomorphism in `Dynamic.Levi.PointwiseQuotient`
by `CommHopfAlgCat.Hom.isIso_kernelFppfQuotientHom_of_isIso_pointwise`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The kernel-quotient comparison for the Levi-valued limit is an isomorphism of
fppf sheaf groups. The Levi section lifts every point over its original value algebra. -/
instance isIso_kernelFppfQuotientHom_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (parabolicLimitToLeviCoordinateMap l)) :=
  CommHopfAlgCat.Hom.isIso_kernelFppfQuotientHom_of_isIso_pointwise _
    (isIso_kernelPointwiseQuotientNatTrans_parabolicLimitToLeviCoordinateMap l)

private theorem parabolicUnipotentKernel_eq (l : H →ₐc[R] LaurentPolynomial R) :
    (⟨l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom,
      isNormal_unipotentDefiningHopfIdeal_map_parabolic l⟩ :
      {I : HopfIdeal R (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)) // I.IsNormal}) =
      ⟨CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l),
        CommHopfAlgCat.isNormal_kernelHopfIdeal _⟩ :=
  Subtype.ext (kernelHopfIdeal_parabolicLimitToLeviCoordinateMap l).symm

/-- **The fppf quotient `P(λ)/U(λ)` is the dynamic Levi `Z(λ)`.** The subgroup in the
quotient is given by its actual defining ideal inside the parabolic coordinate ring. -/
noncomputable def parabolicLeviFppfQuotientIso (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.fppfQuotientSheaf
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom)
        (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) ≅
      CommHopfAlgCat.pointsFppfGroupObject
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (leviDefiningHopfIdeal l)) :=
  eqToIso (congrArg (fun I ↦ CommHopfAlgCat.fppfQuotientSheaf _ I.val I.property)
    (parabolicUnipotentKernel_eq l)) ≪≫
    asIso (CommHopfAlgCat.kernelFppfQuotientHom (parabolicLimitToLeviCoordinateMap l))

/-- The quotient identification carries the projection onto `P(λ)/U(λ)` to the
dynamic limit with values in the Levi. -/
@[simp↓, reassoc (attr := simp↓)]
theorem fppfQuotientProjection_comp_parabolicLeviFppfQuotientIso_hom
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.fppfQuotientProjection
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom)
        (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) ≫
        (parabolicLeviFppfQuotientIso l).hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap (parabolicLimitToLeviCoordinateMap l) := by
  rw [parabolicLeviFppfQuotientIso, Iso.trans_hom, eqToIso.hom, asIso_hom,
    ← Category.assoc]
  have ht := eqToHom_naturality
    (fun I : {I : HopfIdeal R
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)) // I.IsNormal} ↦
      CommHopfAlgCat.fppfQuotientProjection _ I.val I.property)
    (parabolicUnipotentKernel_eq l)
  simp only [eqToHom_refl, Category.id_comp] at ht
  rw [ht, CommHopfAlgCat.fppfQuotientProjection_comp_kernelFppfQuotientHom]

end BialgHom
