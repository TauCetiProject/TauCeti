/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Torsor
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The spectrum of the invariants as a quotient scheme

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `N` be the closed
subgroup cut out by a Hopf ideal `I`, and let `B = H^{co H/I}` be the algebra of functions on `G`
invariant under right translation by `N`. The inclusion `B ⟶ H` gives a morphism
`q : Spec H ⟶ Spec B` of schemes over `Spec R`, which is constant on the left cosets of `N`.

When restriction to `B` identifies the fppf homogeneous quotient `G/N` with the sheaf represented
by `B` (`TauCeti.HopfIdeal.fppfHomogeneousQuotientToCoinvariantsPoints` is an isomorphism), the
scheme `Spec B` represents `G/N` and the quotient projection onto it is `q`. This file records
that identification, so that the results on schemes representing a homogeneous quotient apply to
`Spec B` with its explicit projection:

* `q` is the quotient of `G` by `N` among all schemes over `Spec R`, affine or not: a morphism
  `Spec H ⟶ Y` invariant under right multiplication by `N` factors uniquely through `q`;
* the kernel pair of `q` is `G × N`, through `(g, n) ↦ (g, gn)`;
* `q` is surjective.

The hypothesis holds for a linearly reductive closed subgroup of a geometrically reduced affine
group of finite type over a field
(`TauCeti.HopfIdeal.isIso_fppfHomogeneousQuotientToCoinvariantsPoints_of_isLinearlyReductive`),
in particular for a reductive closed subgroup in characteristic zero, where it is the affine
direction of Matsushima's criterion. There `H` is moreover faithfully flat over `B`
(`TauCeti.HopfIdeal.faithfullyFlat_coinvariants_of_isLinearlyReductive`).

## Main declarations

* `TauCeti.HopfIdeal.mapMulEquiv_mul_comp_specMap_coinvariants`: `q` is invariant under right
  multiplication by `N`, with no hypothesis on `I`.
* `TauCeti.HopfIdeal.fppfHomogeneousQuotientIsoPointsSheafCoinvariants`: `Spec B` represents the
  fppf homogeneous quotient, and the quotient projection onto it is `q`
  (`representedQuotientProjection_fppfHomogeneousQuotientIsoPointsSheafCoinvariants`).
* `TauCeti.HopfIdeal.existsUnique_specMap_coinvariants_comp_eq`: the universal property of `q`
  for morphisms to an arbitrary scheme over `Spec R`.
* `TauCeti.HopfIdeal.isPullback_specMap_coinvariants`: the kernel pair of `q` is `G × N`.
* `TauCeti.HopfIdeal.surjective_specMap_coinvariants`: `q` is surjective.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c and Appendix B (quotients).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15--16.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory

namespace TauCeti.HopfIdeal

universe u

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} (I : HopfIdeal R H)

/-- The image of a point `g` of `G = Spec H` under `Spec H ⟶ Spec H^{co H/I}` is the point of
`Spec H^{co H/I}` given by the restriction of `g` to the coinvariants. -/
theorem mapMulEquiv_comp_specMap_coinvariants {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    Spec.mapMulEquiv g ≫
        (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
          (Spec (CommRingCat.of R)) =
      (algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (g.ofConv.comp I.coinvariants.val)).op := by
  -- The morphism induced by the inclusion of the coinvariants is the image of that inclusion
  -- under `algSpec`: the two have the same underlying morphism of schemes, by
  -- `algSpec_map_left_ofAlgHom`.
  have hval : (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
        (Spec (CommRingCat.of R)) =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom I.coinvariants.val).op :=
    Over.OverMorphism.ext (algSpec_map_left_ofAlgHom R I.coinvariants.val).symm
  rw [CommHopfAlgCat.mapMulEquiv_eq_algSpec_map, hval, CommAlgCat.ofHom_comp, op_comp,
    Functor.map_comp]
  -- Both sides are now the same composite. They differ only in how its objects are written,
  -- `(Spec A).asOver (Spec R)` on the left and `(algSpec R).obj (op A)` on the right, the
  -- identification of objects that the statement already uses.
  rfl

/-- The morphism `Spec H ⟶ Spec H^{co H/I}` is invariant under right multiplication by the
closed subgroup cut out by `I`, on points with values in every algebra. -/
theorem mapMulEquiv_mul_comp_specMap_coinvariants {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (n : CommHopfAlgCat.quotientPointsSubgroup H I A) :
    Spec.mapMulEquiv (g * n.val) ≫
        (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
          (Spec (CommRingCat.of R)) =
      Spec.mapMulEquiv g ≫
        (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
          (Spec (CommRingCat.of R)) := by
  rw [mapMulEquiv_comp_specMap_coinvariants, mapMulEquiv_comp_specMap_coinvariants]
  exact congrArg (fun f ↦ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op)
    (AlgHom.ext fun x ↦ ofConv_mul_apply_of_mem_coinvariants x.property g n.property)

/-- On points, the morphism `Spec H ⟶ Spec H^{co H/I}` is restriction to the coinvariants,
`TauCeti.HopfIdeal.toCoinvariantsPoints`, read through the identification of the sheaf represented
by `H^{co H/I}` with the sheaf of points of its spectrum. -/
theorem specPointsHomEquiv_specMap_coinvariants :
    _root_.CommHopfAlgCat.specPointsHomEquiv H _
        ((Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
          (Spec (CommRingCat.of R))) =
      I.toCoinvariantsPoints ≫
        (CommAlgCat.uliftYonedaIsoPointsSheaf (CommAlgCat.of R I.coinvariants)).hom.hom := by
  ext A ⟨g⟩
  exact (_root_.CommHopfAlgCat.specPointsHomEquiv_apply_app_apply H _ A g).trans <|
    (congrArg ULift.up (I.mapMulEquiv_comp_specMap_coinvariants g)).trans <|
      (CommAlgCat.uliftYonedaIsoPointsSheaf_hom_hom_app_apply _ A _).symm.trans <|
        congrArg _ (I.toCoinvariantsPoints_app_apply A g).symm

section Represented

variable [IsIso I.fppfHomogeneousQuotientToCoinvariantsPoints]

/-- **The spectrum of the invariants represents the homogeneous quotient.** When restriction to
the coinvariants identifies the fppf homogeneous quotient `G/N` with the sheaf represented by
`H^{co H/I}`, the quotient is the fppf sheaf of points of the scheme `Spec H^{co H/I}` over
`Spec R`. -/
noncomputable def fppfHomogeneousQuotientIsoPointsSheafCoinvariants :
    CommHopfAlgCat.fppfHomogeneousQuotient H I ≅
      CommAlgCat.pointsSheaf
        ((Spec (CommRingCat.of I.coinvariants)).asOver (Spec (CommRingCat.of R))) :=
  asIso I.fppfHomogeneousQuotientToCoinvariantsPoints ≪≫
    CommAlgCat.uliftYonedaIsoPointsSheaf (CommAlgCat.of R I.coinvariants)

/-- The representing isomorphism is restriction to the coinvariants followed by the passage from
algebra maps out of `H^{co H/I}` to points of its spectrum. -/
@[simp]
theorem fppfHomogeneousQuotientIsoPointsSheafCoinvariants_hom :
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants.hom =
      I.fppfHomogeneousQuotientToCoinvariantsPoints ≫
        (CommAlgCat.uliftYonedaIsoPointsSheaf (CommAlgCat.of R I.coinvariants)).hom :=
  (rfl)

/-- **The quotient projection onto `Spec H^{co H/I}` is induced by the inclusion of the
coinvariants.** -/
@[simp]
theorem representedQuotientProjection_fppfHomogeneousQuotientIsoPointsSheafCoinvariants :
    _root_.CommHopfAlgCat.representedQuotientProjection H I
        I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants =
      (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
        (Spec (CommRingCat.of R)) := by
  apply (_root_.CommHopfAlgCat.specPointsHomEquiv H _).injective
  rw [_root_.CommHopfAlgCat.specPointsHomEquiv_representedQuotientProjection,
    specPointsHomEquiv_specMap_coinvariants,
    fppfHomogeneousQuotientIsoPointsSheafCoinvariants_hom,
    ObjectProperty.FullSubcategory.comp_hom,
    fppfHomogeneousQuotientProjection_comp_toCoinvariantsPoints_assoc]

/-- **Universal property of `Spec H^{co H/I}` among schemes.** Suppose that `Spec H^{co H/I}`
represents the homogeneous quotient `G/N`, and let `Y` be a scheme over `Spec R`, not necessarily
affine. Every morphism `Spec H ⟶ Y` over `Spec R` that is invariant under right multiplication by
`N` factors uniquely through the morphism `Spec H ⟶ Spec H^{co H/I}` induced by the inclusion of
the coinvariants. Conversely every morphism that factors is invariant, by
`TauCeti.HopfIdeal.mapMulEquiv_mul_comp_specMap_coinvariants`. -/
theorem existsUnique_specMap_coinvariants_comp_eq {Y : Over (Spec (CommRingCat.of R))}
    (q : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y)
    (hq : ∀ (A : CommAlgCat.{u} R) (g : HopfAlgebra.points (R := R) (H := H) A)
      (n : CommHopfAlgCat.quotientPointsSubgroup H I A),
      Spec.mapMulEquiv (g * n.val) ≫ q = Spec.mapMulEquiv g ≫ q) :
    ∃! f : (Spec (CommRingCat.of I.coinvariants)).asOver (Spec (CommRingCat.of R)) ⟶ Y,
      (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
        (Spec (CommRingCat.of R)) ≫ f = q := by
  refine ⟨_root_.CommHopfAlgCat.representedQuotientDesc H I
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants q hq, ?_, fun f hf ↦ ?_⟩
  · simpa using _root_.CommHopfAlgCat.representedQuotientProjection_comp_desc H I
      I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants q hq
  · exact (_root_.CommHopfAlgCat.eq_representedQuotientDesc_iff H I
      I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants q hq f).mpr (by simpa using hf)

/-- **The kernel pair of `Spec H ⟶ Spec H^{co H/I}` is `G × N`.** When `Spec H^{co H/I}`
represents the homogeneous quotient `G/N`, the square formed by the projection `(g, n) ↦ g`, the
right action `(g, n) ↦ gn` and two copies of the morphism induced by the inclusion of the
coinvariants is a pullback of schemes over `Spec R`: `(g, n) ↦ (g, gn)` identifies `G × N` with
`G ×_{G/N} G`. -/
theorem isPullback_specMap_coinvariants :
    IsPullback (fst _ _)
      (rightTranslationAlong ((Spec.map
        (CommRingCat.ofHom (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R))))
      ((Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
        (Spec (CommRingCat.of R)))
      ((Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)).asOver
        (Spec (CommRingCat.of R))) := by
  simpa using _root_.CommHopfAlgCat.isPullback_representedQuotientTorsor H I
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants

/-- When `Spec H^{co H/I}` represents the homogeneous quotient `G/N`, the morphism
`Spec H ⟶ Spec H^{co H/I}` induced by the inclusion of the coinvariants is surjective: every
prime of the coinvariants is the contraction of a prime of `H`. -/
instance surjective_specMap_coinvariants :
    Surjective (Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)) := by
  have h := _root_.CommHopfAlgCat.instSurjectiveRepresentedQuotientProjectionLeft H I
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants
  rwa [representedQuotientProjection_fppfHomogeneousQuotientIsoPointsSheafCoinvariants] at h

end Represented

end TauCeti.HopfIdeal
