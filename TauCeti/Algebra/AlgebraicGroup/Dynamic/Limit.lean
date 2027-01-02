/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Naturality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel

/-!
# The represented dynamic limit

For a cocharacter `l` of an affine group, the dynamic limit on its parabolic subgroup
is a morphism of affine groups. Its coordinate morphism sends a function to the constant
Laurent coefficient of universal conjugation, restricted to the parabolic. Its
scheme-theoretic kernel is the dynamic unipotent subgroup, including on nonreduced value
algebras. Restriction to the Levi subgroup recovers its ambient inclusion.

The coordinate formula computes the limit of any parabolic point over a commutative value
algebra in an arbitrary universe. The kernel identity identifies the quotient of the
parabolic coordinate algebra defining the fibre over the identity with the coordinate
algebra of the dynamic unipotent subgroup.
The isomorphism `BialgHom.parabolicLimitKernelIso` realizes this identification as an
isomorphism of group schemes over the base, compatible with their inclusions into the parabolic.

Over any commutative base ring, the dynamic limit factors through the Levi.
The Levi inclusion is a section and the kernel is the dynamic unipotent subgroup.
On coordinate rings, the constant Laurent coefficient of the conjugation family of a function
vanishing on `Z(λ)` vanishes on `P(λ)`
(`BialgHom.coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal`). The same
statement for the kernels of linear maps is
`TauCeti.Cocharacter.ker_le_ker_comp_conjugationCoeff_zero`.
For any function on `P(λ)`, that coefficient is its restriction to `Z(λ)` pulled back along the
limit (`BialgHom.parabolicLimitToLeviCoordinateMap_quotientMapOfLe_apply`).

A homomorphism `f` into `P(λ)` has a limit `BialgHom.limitBialgHom`, which is a homomorphism into
`Z(λ)`. For a cocharacter `f` this is again a cocharacter.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The coordinate morphism of the dynamic limit `P(l) → G`. Its direction is
`O(G) → O(P(l))`, opposite to the morphism of affine groups. -/
noncomputable def parabolicLimitCoordinateMap (l : H →ₐc[R] LaurentPolynomial R) :
    _root_.CommHopfAlgCat.of R H ⟶
      CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l) :=
  CommHopfAlgCat.homOfPointsMap
    ((parabolicPointsIso l).hom ≫ limitToLeviNatTrans l ≫ leviFunctorIncl l)

/-- The dynamic limit coordinate morphism evaluates the universal constant coefficient on
the parabolic quotient. -/
-- The categorical morphism carries sealed object types, so use this formula with `rw`.
theorem parabolicLimitCoordinateMap_apply (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    (parabolicLimitCoordinateMap l).hom h =
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)).hom ((conjugationAlgHom l h).coeff 0) := by
  let P := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal l)
  let A := CommAlgCat.of R P
  let q : HopfAlgebra.points (R := R) (H := P) A := toConv (AlgHom.id R P)
  have hm :
      (CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitCoordinateMap l)).app A q =
        limit A l ((parabolicPointsIso l).hom.app A q) := by
    rw [parabolicLimitCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap]
    -- The component has a sealed functor-object domain. Naming that carrier lets the
    -- categorical composition rules apply to the quotient point.
    change (((parabolicPointsIso l).hom ≫ limitToLeviNatTrans l ≫
      leviFunctorIncl l).app A)
      (show (HopfAlgebra.pointsFunctor (R := R) (H := P)).obj A from q) = _
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      limitToLeviNatTrans_app, leviFunctorIncl_app]
    exact coe_limitToLevi_apply A l _
  let g : parabolic A l := (parabolicPointsIso l).hom.app A q
  have hg : g.val = CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal l) A q :=
    coe_parabolicPointsIso_hom_app_apply l A q
  have hv : q.ofConv ((parabolicLimitCoordinateMap l).hom h) =
      (limit A l g).ofConv h :=
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
      (parabolicLimitCoordinateMap l) A q h).symm.trans
      (congrArg (fun p : WithConv (H →ₐ[R] A) ↦ p.ofConv h) hm)
  rw [limit_apply_eq_coeff_conjugate, coeff_conjugate, hg,
    CommHopfAlgCat.quotientPointsHom_apply] at hv
  simpa only [q, A, P, ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply,
    BialgHom.coe_toAlgHom] using hv

/-- On every commutative value algebra, precomposition by the coordinate morphism is
exactly the dynamic limit of the represented parabolic point. -/
-- Sealed functor-object carriers prevent this formula from matching even its own LHS with simp.
-- Use `rw [mapPointsFunctor_parabolicLimitCoordinateMap_app]` in importing modules.
theorem mapPointsFunctor_parabolicLimitCoordinateMap_app
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (parabolicLimitCoordinateMap l)).app A g =
      limit A l ((parabolicPointsIso l).hom.app A g) := by
  let p : parabolic A l := (parabolicPointsIso l).hom.app A g
  have hp : p.val = CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal l) A g :=
    coe_parabolicPointsIso_hom_app_apply l A g
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro h
  suffices hv : g.ofConv ((parabolicLimitCoordinateMap l).hom h) =
      (limit A l p).ofConv h by
    exact (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
      (parabolicLimitCoordinateMap l) A g h).trans hv
  rw [parabolicLimitCoordinateMap_apply, limit_apply_eq_coeff_conjugate,
    coeff_conjugate, hp, CommHopfAlgCat.quotientPointsHom_apply]
  rfl

/-- Restricting the represented limit to the Levi subgroup gives its ambient inclusion. -/
@[simp]
theorem parabolicLimitCoordinateMap_comp_quotientMapOfLe
    (l : H →ₐc[R] LaurentPolynomial R) :
    parabolicLimitCoordinateMap l ≫
        CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) =
      CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l) := by
  apply _root_.CommHopfAlgCat.hom_ext
  ext h
  rw [_root_.CommHopfAlgCat.comp_apply, parabolicLimitCoordinateMap_apply,
    ← _root_.CommHopfAlgCat.comp_apply,
    CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
  simp

/-- The scheme-theoretic kernel of the dynamic limit is the dynamic unipotent subgroup.
The ideal is written in the parabolic coordinate algebra by mapping the ambient unipotent
ideal through the parabolic quotient. -/
theorem kernelHopfIdeal_parabolicLimitCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.kernelHopfIdeal (parabolicLimitCoordinateMap l) =
      (unipotentDefiningHopfIdeal l).map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom := by
  let q := CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal l)
  let K := CommHopfAlgCat.kernelHopfIdeal (parabolicLimitCoordinateMap l)
  have hq : Function.Surjective q.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  apply le_antisymm
  · rw [← HopfIdeal.toIdeal_le_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal,
      Ideal.map_le_iff_le_comap]
    intro h hh
    have hc : Coalgebra.counit (R := R) h = 0 :=
      (HopfIdeal.mem_augmentation R H).mp (HopfIdeal.mem_toIdeal.mp hh)
    have hm := HopfIdeal.mem_map_of_mem q.hom
      (coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal l h)
    apply Ideal.mem_comap.mpr
    apply HopfIdeal.mem_toIdeal.mpr
    have hm' : q.hom ((conjugationAlgHom l h).coeff 0) ∈
        (unipotentDefiningHopfIdeal l).map q.hom := by
      simpa only [hc, map_zero, sub_zero] using hm
    exact (parabolicLimitCoordinateMap_apply l h).symm ▸ hm'
  · rw [HopfIdeal.map_le_iff_le_comapOfSurjective hq,
      unipotentDefiningHopfIdeal_le_iff]
    constructor
    · intro h hh
      apply HopfIdeal.mem_comapOfSurjective.mpr
      have hz := (CommHopfAlgCat.mkQuotient_eq_zero_iff
        (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l) h).mpr hh
      exact hz ▸ K.toIdeal.zero_mem
    · intro h
      apply HopfIdeal.mem_comapOfSurjective.mpr
      have hc : Coalgebra.counit (R := R)
          (h - algebraMap R H (Coalgebra.counit (R := R) h)) = 0 := by simp
      have hm := CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation
        (parabolicLimitCoordinateMap l) hc
      have hm' : (parabolicLimitCoordinateMap l).hom h -
          algebraMap R _ (Coalgebra.counit (R := R) h) ∈ K := by
        simpa only [map_sub, AlgHomClass.commutes] using hm
      rw [parabolicLimitCoordinateMap_apply] at hm'
      simpa only [map_sub, AlgHomClass.commutes] using hm'

/-- The scheme-theoretic kernel of the dynamic limit is canonically the group scheme
represented by the dynamic unipotent Hopf quotient. -/
noncomputable def parabolicLimitKernelIso (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.kernelSpec (parabolicLimitCoordinateMap l) ≅
      CommHopfAlgCat.quotientSpec (_root_.CommHopfAlgCat.of R H)
        (unipotentDefiningHopfIdeal l) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
    (CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
      (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l))
      (CommHopfAlgCat.quotientMapOfLe_surjective _ _)
      (by rw [kernelHopfIdeal_parabolicLimitCoordinateMap]
          exact CommHopfAlgCat.kerOfSurjective_quotientMapOfLe
            (_root_.CommHopfAlgCat.of R H)
            (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l))).symm.op

/-- Under the kernel identification, the unipotent inclusion into the parabolic is the
canonical kernel inclusion. -/
@[simp]
theorem parabolicLimitKernelIso_hom_comp_quotientSpecMapOfLe
    (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicLimitKernelIso l).hom ≫
        CommHopfAlgCat.quotientSpecMapOfLe (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l) =
      CommHopfAlgCat.kernelSpecι (parabolicLimitCoordinateMap l) := by
  rw [parabolicLimitKernelIso, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
    CommHopfAlgCat.quotientSpecMapOfLe_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def,
    ← (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map_comp, ← op_comp,
    CommHopfAlgCat.Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv]

private theorem leviDefiningHopfIdeal_le_ker_parabolicLimitCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    (leviDefiningHopfIdeal l).toIdeal ≤
      RingHom.ker (parabolicLimitCoordinateMap l).hom.toAlgHom.toRingHom := by
  let P := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal l)
  let A := CommAlgCat.of R P
  let q : HopfAlgebra.points (R := R) (H := P) A := toConv (AlgHom.id R P)
  have hg := (mem_levi_iff_toIdeal_le_ker l _).mp
    (limit_mem_levi ((parabolicPointsIso l).hom.app A q))
  rwa [← mapPointsFunctor_parabolicLimitCoordinateMap_app l A q,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv, ofConv_toConv,
    AlgHom.id_comp] at hg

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

/-- The dynamic unipotent subgroup is normal in the represented dynamic parabolic. -/
theorem isNormal_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.map
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)).hom).IsNormal := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact CommHopfAlgCat.isNormal_kernelHopfIdeal _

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

/-! ### The limit of a homomorphism -/

section LimitBialgHom

variable {K : Type w} [CommRing K] [Bialgebra R K]

/-- **The limit of a homomorphism into a dynamic parabolic subgroup.** Let `f` present a
homomorphism `Spec K → G` of affine monoids over `R` whose image lies in `P(l)`. The limit
`lim_{t → 0} l(t) f(y) l(t)⁻¹` of its values is again a homomorphism `Spec K → G`, the composite of
`Spec K → P(l)` and the limit morphism `P(l) → G`, whose image lies in `Z(l)`. This is its
coordinate map. -/
noncomputable def limitBialgHom (l : H →ₐc[R] LaurentPolynomial R) (f : H →ₐc[R] K)
    (hf : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom) :
    H →ₐc[R] K :=
  (Bialgebra.Quotient.liftBialgHom _ f hf).comp (parabolicLimitCoordinateMap l).hom

/-- The coordinate map of the limit of a homomorphism takes a function to the value of `f` at the
constant Laurent coefficient of its conjugation family. -/
@[simp]
theorem limitBialgHom_apply (l : H →ₐc[R] LaurentPolynomial R) (f : H →ₐc[R] K)
    (hf : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom) (h : H) :
    limitBialgHom l f hf h = f ((conjugationAlgHom l h).coeff 0) := by
  rw [limitBialgHom, BialgHom.comp_apply, parabolicLimitCoordinateMap_apply,
    CommHopfAlgCat.hom_mkQuotient, Bialgebra.Quotient.mkBialgHom_apply,
    Bialgebra.Quotient.liftBialgHom_mk]

/-- The limit of a homomorphism into `P(l)` takes values in `Z(l)`. -/
theorem leviDefiningHopfIdeal_le_ker_limitBialgHom (l : H →ₐc[R] LaurentPolynomial R)
    (f : H →ₐc[R] K)
    (hf : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom) :
    (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker (limitBialgHom l f hf).toAlgHom.toRingHom := by
  intro x hx
  rw [BialgHom.mem_ker_toAlgHom_toRingHom, limitBialgHom_apply]
  exact BialgHom.mem_ker_toAlgHom_toRingHom.mp
    (hf (coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l hx))

/-- On points, the limit of a homomorphism `f` into `P(l)` sends `y` to the dynamic limit
`lim_{t → 0} l(t) f(y) l(t)⁻¹` of the point `f(y)` of `P(l)`. -/
theorem mapDomain_limitBialgHom (l : H →ₐc[R] LaurentPolynomial R) (f : H →ₐc[R] K)
    (hf : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom)
    {A : Type*} [CommRing A] [Algebra R A] (y : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain (limitBialgHom l f hf) y =
      limit A l ⟨BialgHom.mapDomain f y, (mem_parabolic_iff_toIdeal_le_ker l _).mpr fun x hx ↦ by
        rw [RingHom.mem_ker]
        simp [BialgHom.mem_ker_toAlgHom_toRingHom.mp (hf hx)]⟩ := by
  ext h
  rw [BialgHom.mapDomain_apply_apply, limitBialgHom_apply, limit_apply_eq_coeff_conjugate,
    coeff_conjugate, BialgHom.mapDomain_apply_apply]

/-- A homomorphism into `Z(l)` is its own limit. -/
theorem limitBialgHom_eq_self {l : H →ₐc[R] LaurentPolynomial R} {f : H →ₐc[R] K}
    (hf : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom) :
    limitBialgHom l f ((HopfIdeal.toIdeal_le_toIdeal.mpr
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).trans hf) = f := by
  ext h
  have h0 := hf (Ideal.Quotient.eq.mp (l.mk_leviDefiningHopfIdeal_coeff_zero_conjugationAlgHom h))
  rw [BialgHom.mem_ker_toAlgHom_toRingHom, map_sub, sub_eq_zero] at h0
  rw [limitBialgHom_apply, h0]

end LimitBialgHom

end BialgHom

namespace TauCeti.Cocharacter

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **Restricting limits to the dynamic parabolic factors through the dynamic Levi**, in terms of
kernels. Let `p` be a linear map on functions whose kernel lies in the ideal of the dynamic Levi
`Z(λ)`, such as the restriction to a subgroup containing `Z(λ)`, and let `f` be a linear map
vanishing on the ideal of the dynamic parabolic `P(λ)`. Then `f ∘ c₀` vanishes on the kernel of
`p`, where `c₀` is the constant coefficient of universal conjugation by `λ`. -/
theorem ker_le_ker_comp_conjugationCoeff_zero {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {l : H →ₐc[R] LaurentPolynomial R} {p : H →ₗ[R] M}
    {f : H →ₗ[R] N} (hp : ∀ h, p h = 0 → h ∈ leviDefiningHopfIdeal l)
    (hf : ∀ h ∈ parabolicDefiningHopfIdeal l, f h = 0) :
    LinearMap.ker p ≤ LinearMap.ker (f ∘ₗ conjugationCoeff l 0) := fun h hh ↦ by
  rw [LinearMap.mem_ker, LinearMap.comp_apply, conjugationCoeff_apply]
  exact hf _ (l.coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal (hp h hh))

end TauCeti.Cocharacter
