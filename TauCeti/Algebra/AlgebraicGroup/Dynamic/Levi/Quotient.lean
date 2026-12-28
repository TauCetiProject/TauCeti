/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# The dynamic Levi as an fppf quotient

For a cocharacter `λ` of an affine group scheme, the limit morphism on the dynamic
parabolic factors through the dynamic Levi. Its section is the Levi inclusion and its
scheme-theoretic kernel is the dynamic unipotent subgroup. Consequently the fppf
quotient `P(λ)/U(λ)` is represented by `Z(λ)`, compatibly with the limit projection.
On coordinate rings, the constant Laurent coefficient of the conjugation family of a function
vanishing on `Z(λ)` vanishes on `P(λ)`
(`TauCeti.Cocharacter.coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal`); the same
statement for the kernels of linear maps is
`TauCeti.Cocharacter.ker_le_ker_comp_conjugationCoeff_zero`. If the kernel of a linear map `p` into
a semisimple module lies in the ideal of `Z(λ)`, then the restriction of that coefficient to `P(λ)`
factors linearly through `p` (`TauCeti.Cocharacter.exists_comp_eq_comp_conjugationCoeff_zero`).
For any function on `P(λ)`, that coefficient is its restriction to `Z(λ)` pulled back along the
limit (`BialgHom.parabolicLimitToLeviCoordinateMap_quotientMapOfLe_apply`).

These statements hold over an arbitrary commutative base ring, without smoothness,
reductivity or finite-type hypotheses, and retain the full subgroup scheme structures.
They supply the quotient interpretation of the dynamic Levi decomposition.

The construction uses the represented limit in `Dynamic.Limit` and the fppf first
isomorphism theorem `CommHopfAlgCat.isIso_kernelFppfQuotientHom_of_exists_lift`.
The Levi section provides global lifts over every value algebra.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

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
  exact hf _ (coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l (hp h hh))

/-- **Restricting limits to the dynamic parabolic factors through the dynamic Levi**, in terms of
linear maps. Let `p` be a linear map on functions with values in a semisimple module, for instance
any linear map over a field, whose kernel lies in the ideal of the dynamic Levi `Z(λ)`. Let `f` be a
linear map vanishing on the ideal of the dynamic parabolic `P(λ)`. Then `f ∘ c₀ = δ ∘ p` for a
linear map `δ`, where `c₀` is the constant coefficient of universal conjugation by `λ`. -/
theorem exists_comp_eq_comp_conjugationCoeff_zero {M N : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [AddCommGroup N] [Module R N] {l : H →ₐc[R] LaurentPolynomial R}
    {p : H →ₗ[R] M} {f : H →ₗ[R] N} (hp : ∀ h, p h = 0 → h ∈ leviDefiningHopfIdeal l)
    (hf : ∀ h ∈ parabolicDefiningHopfIdeal l, f h = 0) :
    ∃ δ : M →ₗ[R] N, δ ∘ₗ p = f ∘ₗ conjugationCoeff l 0 :=
  (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule _ _).mpr
    (ker_le_ker_comp_conjugationCoeff_zero hp hf)

end TauCeti.Cocharacter
