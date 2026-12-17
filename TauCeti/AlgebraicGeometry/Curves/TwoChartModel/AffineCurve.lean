/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegrallyClosed
import TauCeti.AlgebraicGeometry.Birational.RationalMap.IsoOfOpenImmersion
import TauCeti.RingTheory.NoetherNormalization.DimensionOne

/-!
# A normal affine curve is open in the projective model of its function field

Let `A` be an integrally closed domain, finitely generated over a field `k`, whose fraction field
`F` is an algebraic function field over `k`: the coordinate ring of a normal affine curve
`C = Spec A`, for instance a smooth affine curve, with function field `F`. This file embeds `C` as
an open subscheme with finite complement in the two-chart model `X_F` of `F`, the regular proper
curve over `k` obtained by normalizing the projective line in `F`.

By Noether normalization, `A` is integral over `k[x]` for some `x ∈ A` transcendental over `k`
(`TauCeti.exists_transcendental_and_isIntegral_adjoin_singleton`). Since `A` is integrally closed,
it is then the integral closure of `k[x]` in `F`, which is the ring of the finite chart of the
two-chart model built from `x` (`TauCeti.algEquivHolomorphyRing`). So `Spec A` is the finite chart
`Spec 𝒪_x` of `X_F`, and the open immersion `C ⟶ X_F` is the inclusion of that chart. The complement
of the finite chart, which consists of the boundary points of `C`, the poles of `x`, is finite
(`TauCeti.AlgebraicGeometry.twoChartModel.finite_compl_range_ιFinite`).

The embedding is unique: any open immersion over `k` of `C` into a regular proper curve `Y` over
`k` is identified with `C ⟶ X_F` by exactly one isomorphism `Y ≅ X_F` over `k`
(`AlgebraicGeometry.Scheme.existsUnique_iso_comp_hom_eq_of_isOpenImmersion`).

## Main definitions

* `TauCeti.AlgebraicGeometry.twoChartModel.ιSpec`: for an integrally closed `A` with fraction
  field `F`, integral over `k[x]`, the open immersion `Spec A ⟶ X_F` onto the finite chart of `x`.

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.ιSpec_eq`: `ιSpec` is `Spec` of the identification of
  `A` with `𝒪_x` followed by the finite chart.
* `TauCeti.AlgebraicGeometry.twoChartModel.range_ιSpec`: `Spec A` has the image of the finite
  chart.
* `TauCeti.AlgebraicGeometry.twoChartModel.finite_compl_range_ιSpec`: `Spec A` has finite
  complement in `X_F`.
* `TauCeti.AlgebraicGeometry.twoChartModel.ιSpec_over`: the open immersion is a morphism over `k`.
* the instance `(ιSpec …).IsOver (Spec k)`, with `Spec A` over `Spec k` through Mathlib's
  `AlgebraicGeometry.specOverSpec`.
* `TauCeti.AlgebraicGeometry.twoChartModel.existsUnique_iso_comp_hom_eq_ιSpec`: any open immersion
  of `Spec A` over `k` into a regular proper curve `Y` over `k` is identified with `ιSpec` by a
  unique isomorphism of `Y` with the two-chart model over `k`.
* `TauCeti.AlgebraicGeometry.twoChartModel.exists_isOpenImmersion_finite_compl_range`: every
  finitely generated integrally closed `k`-domain with function field `F` is, through some
  transcendental `x ∈ F`, an open subscheme over `k` of the two-chart model of `F` built from `x`,
  with finite complement.

## References

* [Stacks Project, Tag 0BY1](https://stacks.math.columbia.edu/tag/0BY1) (a normal curve is an open
  subscheme, with finite complement, of a normal projective curve with the same function field)
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2 and Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F A : Type u} [Field k] [Field F] [Algebra k F]

variable [CommRing A] [Algebra k A] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
  [IsIntegrallyClosed A] (hF : IsFunctionField k F) (x : A)
  [Algebra.IsIntegral (Algebra.adjoin k {x}) A] (hx : algebraMap A F x ≠ 0)

/-- **A normal affine curve is open in the projective model of its function field**: for an
integrally closed domain `A` with fraction field `F`, integral over `k[x]` for some `x ∈ A`, the
open immersion of `Spec A` onto the finite chart `Spec 𝒪_x` of the two-chart model of `F` built
from `x`. It is `Spec` of the identification of `A` with `𝒪_x`
(`TauCeti.algEquivHolomorphyRing`) followed by the chart inclusion (`ιSpec_eq`). -/
noncomputable def ιSpec : Spec (.of A) ⟶ twoChartModel hF hx :=
  Spec.map (algEquivHolomorphyRing hF x).symm.toRingEquiv.toCommRingCatIso.hom ≫ ιFinite hF hx

/-- **`ιSpec` through the finite chart**: the open immersion `Spec A ⟶ X_F` is `Spec` of the
identification of `A` with `𝒪_x` (`TauCeti.algEquivHolomorphyRing`) followed by the finite chart
`ιFinite`. -/
theorem ιSpec_eq : ιSpec hF x hx =
    Spec.map (CommRingCat.ofHom (algEquivHolomorphyRing hF x).symm.toRingHom) ≫ ιFinite hF hx := by
  rw [ιSpec, RingEquiv.toCommRingCatIso_hom, RingEquiv.toRingHom_eq_coe]

instance : IsOpenImmersion (ιSpec hF x hx) := by
  rw [ιSpec]
  infer_instance

/-- **`Spec A` is the finite chart**: the open immersion `ιSpec` has the image of the chart
`Spec 𝒪_x`. -/
theorem range_ιSpec : Set.range (ιSpec hF x hx) = Set.range (ιFinite hF hx) := by
  rw [ιSpec, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective _).range_eq, Set.image_univ]

/-- **`Spec A` has finite complement in the projective model**: only finitely many points of the
two-chart model, the poles of `x`, lie outside the image of `Spec A`. -/
theorem finite_compl_range_ιSpec : (Set.range (ιSpec hF x hx))ᶜ.Finite := by
  rw [range_ιSpec]
  exact finite_compl_range_ιFinite

/-- **The open immersion `Spec A ⟶ X_F` is a morphism over `k`**: followed by the structure
morphism of the two-chart model, it is `Spec` of the structure map `k → A`. -/
@[reassoc]
theorem ιSpec_over : ιSpec hF x hx ≫ (twoChartModel hF hx ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [ιSpec_eq, Category.assoc, ιFinite_over, ← Spec.map_comp]
  congr 1
  ext a
  exact (algEquivHolomorphyRing hF x).symm.commutes a

/-- `ιSpec` is a morphism over `Spec k`, where `Spec A` lies over `Spec k` through Mathlib's
`AlgebraicGeometry.specOverSpec`. -/
instance : (ιSpec hF x hx).IsOver (Spec (.of k)) where
  comp_over := by rw [ιSpec_over, specOverSpec_over]

/-- **The two-chart model is the unique regular compactification of `Spec A`**: if
`j : Spec A ⟶ Y` is an open immersion over `k` into a regular proper curve `Y` over `k`, there is
exactly one isomorphism `e : Y ≅ X_F` over `k` from `Y` to the two-chart model of `F` built from
`x` that restricts to the identity of `Spec A`, that is, with `j ≫ e.hom = ιSpec hF x hx`. -/
theorem existsUnique_iso_comp_hom_eq_ιSpec (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [Y.IsCurveOver k]
    [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] :
    ∃! e : Y ≅ twoChartModel hF hx,
      e.hom.IsOver (Spec (.of k)) ∧ j ≫ e.hom = ιSpec hF x hx := by
  have : Nontrivial A := (IsFractionRing.nontrivial_iff_nontrivial A F).mpr inferInstance
  have : Nonempty (Spec (.of A)) := inferInstanceAs (Nonempty (PrimeSpectrum A))
  exact Scheme.existsUnique_iso_comp_hom_eq_of_isOpenImmersion
    (Scheme.IsCurveOver.valuationRing_stalk k Y) (fun _ ↦ inferInstance) j (ιSpec hF x hx)

omit [Algebra.IsIntegral (Algebra.adjoin k {x}) A] in
variable {x} in
/-- **Every normal affine curve is an open subscheme with finite complement of the projective
model of its function field** (Stacks, Tag 0BY1): if `A` is a finitely generated integrally closed
`k`-domain whose fraction field `F` is an algebraic function field over `k`, then for some
`x ∈ F` transcendental over `k` there is an open immersion over `k` of `Spec A` into the two-chart
model of `F` built from `x`, whose image has finite complement. -/
theorem exists_isOpenImmersion_finite_compl_range [Algebra.FiniteType k A] :
    ∃ (x : F) (hx : x ≠ 0) (f : Spec (.of A) ⟶ twoChartModel hF hx),
      Transcendental k x ∧ IsOpenImmersion f ∧ (Set.range f)ᶜ.Finite ∧
        f.IsOver (Spec (.of k)) := by
  -- `A` has Krull dimension the transcendence degree of `F`, which is one.
  have hA : ringKrullDim A = 1 := by
    rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A F, hF.trdeg_eq_one]
    simp
  obtain ⟨x, hxt, hint⟩ := exists_transcendental_and_isIntegral_adjoin_singleton k A hA
  have hxt' : Transcendental k (algebraMap A F x) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective A F)).mpr hxt
  exact ⟨_, hxt'.ne_zero, ιSpec hF x hxt'.ne_zero, hxt', inferInstance,
    finite_compl_range_ιSpec hF x hxt'.ne_zero, inferInstance⟩

end TauCeti.AlgebraicGeometry.twoChartModel
