/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel

/-!
# The dynamic Levi as a quotient of the dynamic parabolic

For a cocharacter `λ` of an affine group scheme, the limit morphism on the dynamic
parabolic factors through the dynamic Levi. Its section is the Levi inclusion and its
scheme-theoretic kernel is the dynamic unipotent subgroup. Consequently the fppf
quotient `P(λ)/U(λ)` is represented by `Z(λ)`, compatibly with the limit projection.
On coordinate rings, the constant Laurent coefficient of the conjugation family of a function
vanishing on `Z(λ)` vanishes on `P(λ)`
(`TauCeti.Cocharacter.coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal`).
For any function on `P(λ)`, that coefficient is its restriction to `Z(λ)` pulled back along the
limit (`BialgHom.parabolicLimitToLeviCoordinateMap_quotientMapOfLe_apply`).

These statements hold over an arbitrary commutative base ring, without smoothness,
reductivity or finite-type hypotheses, and retain the full subgroup scheme structures.
They supply the quotient interpretation of the dynamic Levi decomposition.

The construction of the fppf quotient uses the represented limit in `Dynamic.Limit` and
the fppf first isomorphism theorem `CommHopfAlgCat.isIso_kernelFppfQuotientHom_of_exists_lift`.
The Levi section provides global lifts over every value algebra.

Since the section exists over the base, sheafification is not needed: the quotient groups
`P(λ)(A)/U(λ)(A)` are already the groups `Z(λ)(A)`, naturally in the value algebra `A`
(`BialgHom.parabolicLeviPointwiseQuotientIso`). The class of a point of `P(λ)` goes to its limit,
and the inverse sends a point of `Z(λ)` to its class.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  [arXiv:1111.1981v4](https://arxiv.org/abs/1111.1981v4), Lemma 4.22: the quotient `P/U ≅ L` for the
  automorphism groups of a filtered fibre functor. Its proof reduces to a split filtration, where
  `P → L` has a section.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v w

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

private theorem leviDefiningHopfIdeal_le_ker_parabolicLimitCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    (leviDefiningHopfIdeal l).toIdeal ≤
      RingHom.ker (parabolicLimitCoordinateMap l).hom.toAlgHom.toRingHom := by
  let P := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal l)
  let A := CommAlgCat.of R P
  let q : HopfAlgebra.points (R := R) (H := P) A := toConv (AlgHom.id R P)
  have hg := limit_mem_levi ((parabolicPointsIso l).hom.app A q)
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg
  intro x hx
  have h := hg x (HopfIdeal.mem_toIdeal.mp hx)
  rw [← mapPointsFunctor_parabolicLimitCoordinateMap_app l A q,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at h
  exact h

/-- The coordinate morphism of the dynamic limit with codomain the Levi subgroup:
contravariantly, `O(Z(λ)) → O(P(λ))`. -/
noncomputable def parabolicLimitToLeviCoordinateMap (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) ⟶
      CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l) :=
  CommHopfAlgCat.liftQuotient (H := _root_.CommHopfAlgCat.of R H)
    (K := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal l))
    (leviDefiningHopfIdeal l) (parabolicLimitCoordinateMap l)
    (leviDefiningHopfIdeal_le_ker_parabolicLimitCoordinateMap l)

/-- The Levi-valued limit followed by the ambient Levi inclusion is the represented limit. -/
@[simp↓, reassoc (attr := simp)]
theorem mkQuotient_comp_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) ≫
        parabolicLimitToLeviCoordinateMap l = parabolicLimitCoordinateMap l :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- On a quotient class, the Levi-valued limit sends a function to the constant Laurent
coefficient of its conjugation family, restricted to the parabolic. -/
@[simp↓]
theorem parabolicLimitToLeviCoordinateMap_mk (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    (parabolicLimitToLeviCoordinateMap l).hom
        ((CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (leviDefiningHopfIdeal l)).hom h) =
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)).hom ((conjugationAlgHom l h).coeff 0) := by
  rw [← _root_.CommHopfAlgCat.comp_apply,
    mkQuotient_comp_parabolicLimitToLeviCoordinateMap, parabolicLimitCoordinateMap_apply]

/-- Inclusion of the dynamic Levi is a section of the Levi-valued limit. -/
@[simp↓, reassoc (attr := simp)]
theorem parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe
    (l : H →ₐc[R] LaurentPolynomial R) :
    parabolicLimitToLeviCoordinateMap l ≫
        CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) = 𝟙 _ := by
  apply CommHopfAlgCat.mkQuotient_hom_ext
  rw [← Category.assoc, mkQuotient_comp_parabolicLimitToLeviCoordinateMap,
    parabolicLimitCoordinateMap_comp_quotientMapOfLe, Category.comp_id]

/-- Restricting to the dynamic Levi a function pulled back along the limit morphism
`P(λ) → Z(λ)` gives the function back: the Levi inclusion is a section of the limit morphism. -/
@[simp↓]
theorem quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply
    (l : H →ₐc[R] LaurentPolynomial R)
    (z : CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l)) :
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom
      ((parabolicLimitToLeviCoordinateMap l).hom z) = z := by
  rw [← _root_.CommHopfAlgCat.comp_apply, parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe,
    _root_.CommHopfAlgCat.id_apply]

/-- Restricting a function on `P(λ)` to the dynamic Levi and pulling it back along the limit
morphism `P(λ) → Z(λ)` gives the constant Laurent coefficient of its conjugation family. This is
not a `simp` lemma, so that `simp` can cancel the inner round trip when the function is itself
pulled back from `Z(λ)`. -/
theorem parabolicLimitToLeviCoordinateMap_quotientMapOfLe_apply (l : H →ₐc[R] LaurentPolynomial R)
    (z : H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) :
    (parabolicLimitToLeviCoordinateMap l).hom
      ((CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom z) =
      (conjugationAlgHom l.parabolicCocharacter z).coeff 0 := by
  obtain ⟨h, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective (_root_.CommHopfAlgCat.of R H) _ z
  rw [← _root_.CommHopfAlgCat.comp_apply (CommHopfAlgCat.mkQuotient _ _),
    CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe, parabolicLimitToLeviCoordinateMap_mk,
    CommHopfAlgCat.hom_mkQuotient, coeff_conjugationAlgHom_map,
    parabolicCocharacter_comp_mkBialgHom]

/-- The coordinate map `O(Z(λ)) → O(P(λ))` of the limit morphism of the dynamic parabolic is
injective: the limit morphism has the Levi inclusion as a section. -/
theorem parabolicLimitToLeviCoordinateMap_injective (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Injective (parabolicLimitToLeviCoordinateMap l).hom :=
  Function.LeftInverse.injective (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)

/-- If the dynamic parabolic is flat over the base, so is the dynamic Levi. Its coordinate
ring is a retract of the parabolic coordinate ring via the limit and the inclusion. -/
instance flat_levi_of_flat_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    [Module.Flat R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l))] :
    Module.Flat R (CommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)) := by
  refine Module.Flat.of_retract l.parabolicLimitToLeviCoordinateMap.hom.toCoalgHom.toLinearMap
    (CommHopfAlgCat.quotientMapOfLe (.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.toCoalgHom.toLinearMap ?_
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.id_apply, CoalgHom.coe_toLinearMap,
    BialgHom.coe_toCoalgHom, l.quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply]

/-- The kernel of the Levi-valued dynamic limit is the dynamic unipotent subgroup,
with its defining ideal transported into the parabolic coordinate algebra. -/
theorem kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l) =
      l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom := by
  rw [← CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective
    (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l))
    (CommHopfAlgCat.mkQuotient_surjective _ _),
    mkQuotient_comp_parabolicLimitToLeviCoordinateMap, kernelHopfIdeal_parabolicLimitCoordinateMap]

/-- The Levi-valued limit is trivial on the dynamic unipotent subgroup. -/
@[simp↓, reassoc (attr := simp)]
theorem parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe_unipotentDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    parabolicLimitToLeviCoordinateMap l ≫
        CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
          l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R _)) := by
  rw [CommHopfAlgCat.comp_eq_unit_comp_counit_iff, CommHopfAlgCat.quotientMapOfLe_ker,
    kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]

/-- A function on `Z(λ)` pulled back along the limit morphism is constant on `U(λ)`, with value its
counit. -/
@[simp↓]
theorem quotientMapOfLe_unipotentDefiningHopfIdeal_parabolicLimitToLeviCoordinateMap_apply
    (l : H →ₐc[R] LaurentPolynomial R) (z : H ⧸ (leviDefiningHopfIdeal l).toIdeal) :
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal).hom
      ((parabolicLimitToLeviCoordinateMap l).hom z) =
        algebraMap R _ (Coalgebra.counit (R := R) z) := by
  rw [← _root_.CommHopfAlgCat.comp_apply,
    parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe_unipotentDefiningHopfIdeal]
  simp

/-- On every value algebra, the ambient point of the Levi-valued limit is the dynamic
limit of the represented parabolic point. -/
theorem quotientPointsHom_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)) A) :
    CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l) A
        ((CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitToLeviCoordinateMap l)).app A g) =
      limit A l ((parabolicPointsIso l).hom.app A g) := by
  exact (CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (H := _root_.CommHopfAlgCat.of R H)
    (K := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal l))
    (leviDefiningHopfIdeal l) (parabolicLimitToLeviCoordinateMap l)
    (parabolicLimitCoordinateMap l) (mkQuotient_comp_parabolicLimitToLeviCoordinateMap l)
    A g).symm.trans (mapPointsFunctor_parabolicLimitCoordinateMap_app l A g)

/-- On points, the limit morphism `P(λ) ⟶ Z(λ)` is surjective over every value algebra: the
Levi inclusion is a section. -/
theorem mapPointsFunctor_parabolicLimitToLeviCoordinateMap_app_surjective
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{v} R) :
    Function.Surjective
      ((CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitToLeviCoordinateMap l)).app A) := by
  intro y
  refine ⟨(CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.quotientMapOfLe
    (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l))).app A y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_comp,
    parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe,
    CommHopfAlgCat.Hom.mapPointsFunctor_id]
  rfl

/-- The dynamic unipotent subgroup is normal in the represented dynamic parabolic. -/
theorem isNormal_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.map
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)).hom).IsNormal := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact CommHopfAlgCat.isNormal_kernelHopfIdeal _

/-- The kernel-quotient comparison for the Levi-valued limit is an isomorphism of
fppf sheaf groups. The Levi section lifts every point over its original value algebra. -/
instance isIso_kernelFppfQuotientHom_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (parabolicLimitToLeviCoordinateMap l)) := by
  apply CommHopfAlgCat.isIso_kernelFppfQuotientHom_of_exists_lift
  intro A y
  let s : CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l) ⟶
      CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) :=
    CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)
  refine ⟨A, 𝟙 A, y.comp s.hom.toAlgHom, ?_, ?_, ?_⟩
  · exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
  · exact RingHom.FinitePresentation.id A
  · ext x
    exact congrArg y (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l x)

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

/-- **The pointwise quotient `P(λ)/U(λ)` is the dynamic Levi `Z(λ)`.** The groups `P(λ)(A)/U(λ)(A)`
and `Z(λ)(A)` are isomorphic, naturally in the value algebra `A`. No sheafification is needed,
because the limit morphism has a section. -/
noncomputable def parabolicLeviPointwiseQuotientIso (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.pointwiseQuotientFunctor.{u, u, v}
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom)
        (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) ≅
      HopfAlgebra.pointsFunctor (R := R)
        (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (leviDefiningHopfIdeal l)) :=
  have := CommHopfAlgCat.isIso_kernelPointwiseQuotientNatTrans.{u, u, v}
    (parabolicLimitToLeviCoordinateMap l)
    (mapPointsFunctor_parabolicLimitToLeviCoordinateMap_app_surjective l)
  eqToIso (congrArg (fun I ↦ CommHopfAlgCat.pointwiseQuotientFunctor _ I.val I.property)
    (parabolicUnipotentKernel_eq l)) ≪≫
    asIso (CommHopfAlgCat.kernelPointwiseQuotientNatTrans (parabolicLimitToLeviCoordinateMap l))

/-- The identification of the pointwise quotient carries the projection onto `P(λ)/U(λ)` to the
dynamic limit with values in the Levi. -/
@[simp↓, reassoc (attr := simp↓)]
theorem pointwiseQuotientProjection_comp_parabolicLeviPointwiseQuotientIso_hom
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.pointwiseQuotientProjection
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal l)).hom)
        (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) ≫
        (parabolicLeviPointwiseQuotientIso.{u, v} l).hom =
      CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitToLeviCoordinateMap l) := by
  rw [parabolicLeviPointwiseQuotientIso, Iso.trans_hom, eqToIso.hom, asIso_hom, ← Category.assoc]
  have ht := eqToHom_naturality
    (fun I : {I : HopfIdeal R
        (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)) // I.IsNormal} ↦
      CommHopfAlgCat.pointwiseQuotientProjection.{u, u, v} _ I.val I.property)
    (parabolicUnipotentKernel_eq l)
  simp only [eqToHom_refl, Category.id_comp] at ht
  rw [ht, CommHopfAlgCat.pointwiseQuotientProjection_comp_kernelPointwiseQuotientNatTrans]

/-- The inverse of the identification includes `Z(λ)` in `P(λ)` and projects to the quotient. This
is not a `simp` lemma, so that `simp` can cancel the isomorphism with its inverse. -/
theorem parabolicLeviPointwiseQuotientIso_inv (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicLeviPointwiseQuotientIso.{u, v} l).inv =
      CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.quotientMapOfLe
          (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)) ≫
        CommHopfAlgCat.pointwiseQuotientProjection
          (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l))
          (l.unipotentDefiningHopfIdeal.map
            (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
              (parabolicDefiningHopfIdeal l)).hom)
          (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) := by
  rw [← cancel_mono (parabolicLeviPointwiseQuotientIso l).hom, Iso.inv_hom_id, Category.assoc,
    pointwiseQuotientProjection_comp_parabolicLeviPointwiseQuotientIso_hom,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_comp,
    parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe,
    CommHopfAlgCat.Hom.mapPointsFunctor_id]

/-- The identification sends the class of a point of `P(λ)` to its limit in `Z(λ)`. Here the class
is the value of the natural projection onto the quotient. -/
@[simp↓]
theorem parabolicLeviPointwiseQuotientIso_hom_app_projection_app
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{v} R)
    (g : (HopfAlgebra.pointsFunctor (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l))).obj A) :
    (parabolicLeviPointwiseQuotientIso l).hom.app A
        ((CommHopfAlgCat.pointwiseQuotientProjection _ _
          (isNormal_unipotentDefiningHopfIdeal_map_parabolic l)).app A g) =
      (CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitToLeviCoordinateMap l)).app A g := by
  rw [← NatTrans.comp_app_apply,
    pointwiseQuotientProjection_comp_parabolicLeviPointwiseQuotientIso_hom]

/-- The identification sends the class of a point of `P(λ)` to its limit in `Z(λ)`. Here the class
is an element of the quotient group at `A`. -/
@[simp↓]
theorem parabolicLeviPointwiseQuotientIso_hom_app_mk (l : H →ₐc[R] LaurentPolynomial R)
    (A : CommAlgCat.{v} R)
    (g : HopfAlgebra.points (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)) A) :
    (parabolicLeviPointwiseQuotientIso l).hom.app A
        (eqToHom (CommHopfAlgCat.pointwiseQuotientFunctor_obj _ _
            (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) A).symm
          (CommHopfAlgCat.pointwiseQuotientMk _ _
            (isNormal_unipotentDefiningHopfIdeal_map_parabolic l) A g)) =
      (CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitToLeviCoordinateMap l)).app A g := by
  have h := parabolicLeviPointwiseQuotientIso_hom_app_projection_app l A g
  rw [CommHopfAlgCat.pointwiseQuotientProjection_app] at h
  -- The projection in `h` is now the composite of the quotient map and `eqToHom`. Its value at `g`
  -- is by definition `eqToHom` applied to the class of `g`.
  exact h

/-- The inverse identification sends a point of `Z(λ)` to its class as a point of `P(λ)`. This is
not a `simp` lemma, so that `simp` can cancel the isomorphism with its inverse. -/
theorem parabolicLeviPointwiseQuotientIso_inv_app (l : H →ₐc[R] LaurentPolynomial R)
    (A : CommAlgCat.{v} R)
    (y : (HopfAlgebra.pointsFunctor (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l))).obj A) :
    (parabolicLeviPointwiseQuotientIso l).inv.app A y =
      (CommHopfAlgCat.pointwiseQuotientProjection _ _
          (isNormal_unipotentDefiningHopfIdeal_map_parabolic l)).app A
        ((CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.quotientMapOfLe
          (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l))).app A y) := by
  rw [parabolicLeviPointwiseQuotientIso_inv, NatTrans.comp_app_apply]

end BialgHom

namespace TauCeti.Cocharacter

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **The limit of a point of the dynamic parabolic lies in the dynamic Levi.** If a function `h`
vanishes on the dynamic Levi `Z(λ)`, the constant Laurent coefficient of its conjugation family
vanishes on the dynamic parabolic `P(λ)`. -/
theorem coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) {h : H} (hh : h ∈ leviDefiningHopfIdeal l) :
    (conjugationAlgHom l h).coeff 0 ∈ parabolicDefiningHopfIdeal l := by
  have hz := (CommHopfAlgCat.mkQuotient_eq_zero_iff
    (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) h).mpr hh
  have h₀ := l.parabolicLimitToLeviCoordinateMap_mk h
  rw [hz, map_zero] at h₀
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff
    (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l) _).mp h₀.symm

end TauCeti.Cocharacter
