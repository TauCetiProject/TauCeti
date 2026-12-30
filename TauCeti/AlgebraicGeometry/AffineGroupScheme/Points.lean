/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.RelativeHom
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Scheme points and coordinate Hopf-algebra points

For a commutative Hopf algebra `H` over `R`, `WithConv.toGroupSection` sends a convolution
point to a section of `Spec H` over `Spec R`. The map preserves multiplication, the unit and
inverses and is bijective
(`WithConv.toGroupSection_bijective`).

For an arbitrary affine group scheme, the counit
`TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso` transports
`CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor` to its coordinate Hopf algebra.
The resulting natural isomorphism of group-valued functors on commutative algebras retains
multiplication as well as naturality. Both component formulas are explicit: pass to the Hopf
spectrum through that counit, then use the spectrum-points equivalence. No finite-type
or smoothness hypothesis is needed.

The naturality calculation is `TauCeti.CommHopfAlgCat.mapMulEquiv_mapValue`.

For a commutative bialgebra `H` over `R` and an arbitrary scheme `T` over `Spec R`,
`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv` identifies the monoid of `T`-points of
`Spec H` with the algebra homomorphisms `H → Γ(T, ⊤)` under convolution, for the algebra structure
`AlgebraicGeometry.Scheme.Hom.sectionsAlgebra`. The underlying bijection is
`AlgebraicGeometry.schemePointsSectionsEquiv`, which needs only an algebra `H`
(`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_eq_toConv`). So a point acts on functions by
pullback (`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_apply`), naturally in `T`
(`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_precomp`) and in `H`
(`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_mapDomain`). Conversely, the point of an
algebra homomorphism is the one given by `AlgebraicGeometry.schemePointsSectionsEquiv`
(`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_symm_apply`), and it factors through the
canonical morphism `T ⟶ Spec Γ(T, ⊤)`
(`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv_symm_apply_left`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace WithConv

open MonoidalCategory

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Convolution points correspond multiplicatively to sections of the group scheme.
The group object of `hopfSpec` carries the same multiplication as the affine spectrum
in `Spec.mapMulEquiv` by definition. -/
noncomputable def groupSectionMulEquiv :
    WithConv (H →ₐ[R] R) ≃*
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
        Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)))) :=
  Spec.mapMulEquiv.trans (specSectionsMulEquiv R
    (Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))).symm

/-- The section corresponding to a convolution point. -/
noncomputable def toGroupSection (g : WithConv (H →ₐ[R] R)) :
    𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))) :=
  groupSectionMulEquiv g

/-- Evaluation of the multiplicative equivalence gives the group section of the point. -/
@[simp↓]
theorem groupSectionMulEquiv_apply (g : WithConv (H →ₐ[R] R)) :
    groupSectionMulEquiv g = g.toGroupSection :=
  (rfl)

/-- The inverse equivalence recovers the original point from its section. -/
@[simp↓] theorem groupSectionMulEquiv_symm_toGroupSection (g : WithConv (H →ₐ[R] R)) :
    groupSectionMulEquiv.symm g.toGroupSection = g :=
  groupSectionMulEquiv.symm_apply_apply g

/-- The point corresponding to a section gives that section back. -/
@[simp↓] theorem toGroupSection_groupSectionMulEquiv_symm
    (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)))) :
    (groupSectionMulEquiv.symm x).toGroupSection = x :=
  groupSectionMulEquiv.apply_symm_apply x

/-- Cancel the outer inverse before the forward rule rewrites its argument. -/
@[simp↓ high] theorem groupSectionMulEquiv_symm_apply_apply (g : WithConv (H →ₐ[R] R)) :
    groupSectionMulEquiv.symm (groupSectionMulEquiv g) = g :=
  groupSectionMulEquiv.symm_apply_apply g

-- Check cancellation with the ordinary simp set, including the forward simp↓ rule.
example (g : WithConv (H →ₐ[R] R)) :
    groupSectionMulEquiv.symm (groupSectionMulEquiv g) = g := by simp

example (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
    Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)))) :
    groupSectionMulEquiv (groupSectionMulEquiv.symm x) = x := by simp

/-- The group section is the section of the underlying algebra homomorphism. -/
theorem toGroupSection_eq_ofConv_toSection (g : WithConv (H →ₐ[R] R)) :
    g.toGroupSection = g.ofConv.toSection := by
  -- The target of Spec.mapMulEquiv is definitionally the underlying scheme of hopfSpec.
  -- Apply the inverse to the equality of self-algebra points before reducing the composite.
  exact (congrArg (specSectionsMulEquiv R
    (Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))).symm
    ((TauCeti.CommHopfAlgCat.mapMulEquiv_eq_algSpec_map H _ g).trans
      g.ofConv.toUnit_comp_toSection.symm)).trans
        (specSectionsMulEquiv_symm_toUnit_comp R
          (Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))
          g.ofConv.toSection)

/-- Evaluating the group section at the affine base recovers the spectrum map of the point. -/
@[reassoc (attr := simp)]
theorem toUnit_comp_toGroupSection (g : WithConv (H →ₐ[R] R)) :
    CartesianMonoidalCategory.toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫
      g.toGroupSection = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g.ofConv).op := by
  rw [toGroupSection_eq_ofConv_toSection]
  exact g.ofConv.toUnit_comp_toSection

/-- The group-section map respects convolution. -/
@[simp]
theorem toGroupSection_mul (g h : WithConv (H →ₐ[R] R)) :
    (g * h).toGroupSection = g.toGroupSection * h.toGroupSection :=
  map_mul groupSectionMulEquiv g h

/-- The convolution unit gives the identity section. -/
@[simp]
theorem toGroupSection_one : (1 : WithConv (H →ₐ[R] R)).toGroupSection = 1 :=
  map_one (groupSectionMulEquiv (R := R) (H := H))

/-- The section of the inverse is the inverse section. -/
@[simp]
theorem toGroupSection_inv (g : WithConv (H →ₐ[R] R)) :
    (g⁻¹).toGroupSection = g.toGroupSection⁻¹ :=
  map_inv groupSectionMulEquiv g

/-- Every section of the affine group scheme comes from a unique convolution point. -/
theorem toGroupSection_bijective :
    Function.Bijective (WithConv.toGroupSection : WithConv (H →ₐ[R] R) →
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      Grp.X ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))) :=
  (groupSectionMulEquiv (R := R) (H := H)).bijective

end WithConv

namespace TauCeti.AffineGroupSchemeCat

/-- Scheme points of an affine group scheme are naturally the convolution points of the
coordinate Hopf algebra supplied by the affine anti-equivalence. -/
noncomputable def algebraPointsFunctorIsoCoordinatePointsFunctor (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    GroupScheme.algebraPointsFunctor R G.obj ≅
      HopfAlgebra.pointsFunctor (R := R)
        (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
          (CommRingCat.of R)).inverse.obj G).unop) :=
  (Functor.isoWhiskerLeft _
    (yonedaGrp.mapIso (hopfSpecCoordinateHopfAlgebraIso R G))).symm ≪≫
    (_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor _).symm

/-- To read a scheme point as a coordinate point, first pass to the Hopf spectrum using the
inverse counit of the affine anti-equivalence. -/
theorem algebraPointsFunctorIsoCoordinatePointsFunctor_hom_app_apply
    (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R))
    (A : CommAlgCat.{u} R)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    (algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app A p =
      Spec.mapMulEquiv.symm (p ≫ (hopfSpecCoordinateHopfAlgebraIso R G).inv.hom.hom) := by
  rw [algebraPointsFunctorIsoCoordinatePointsFunctor, Iso.trans_hom, NatTrans.comp_app]
  -- Whiskering evaluates `yonedaGrp.mapIso` at `Spec A`; its inverse component is
  -- postcomposition by the inverse counit. Evaluation of the `GrpCat` composite reduces
  -- definitionally to applying the spectrum-points comparison to that composite.
  exact _root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor_inv_app_apply _ A _

/-- A coordinate point defines a scheme point through the counit of the affine
anti-equivalence. -/
theorem algebraPointsFunctorIsoCoordinatePointsFunctor_inv_app_apply
    (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R))
    (A : CommAlgCat.{u} R)
    (p : WithConv (((commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of R)).inverse.obj G).unop →ₐ[R] A)) :
    (algebraPointsFunctorIsoCoordinatePointsFunctor R G).inv.app A p =
      Spec.mapMulEquiv p ≫ (hopfSpecCoordinateHopfAlgebraIso R G).hom.hom.hom := by
  rw [algebraPointsFunctorIsoCoordinatePointsFunctor, Iso.trans_inv, NatTrans.comp_app]
  -- The whiskered `yonedaGrp.mapIso` component is postcomposition by the counit;
  -- evaluation of the `GrpCat` composite reduces definitionally to that operation.
  exact congrArg (fun q ↦ q ≫ (hopfSpecCoordinateHopfAlgebraIso R G).hom.hom.hom)
    (_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor_hom_app_apply _ A p)

end TauCeti.AffineGroupSchemeCat

namespace TauCeti.CommHopfAlgCat

open Scheme.Hom WithConv

variable {R : Type u} [CommRing R] (H : Type u) [CommRing H] [Bialgebra R H]

/-- **Points with values in a scheme, multiplicatively.** For a commutative bialgebra `H` over `R`
and a scheme `T` over `Spec R`, morphisms `T ⟶ Spec H` over `Spec R` are the algebra homomorphisms
`H → Γ(T, ⊤)`, and the equivalence is multiplicative for the convolution product. This is
`schemePointsAlgΓMulEquiv` for the algebra structure `AlgebraicGeometry.Scheme.Hom.sectionsAlgebra`
on `Γ(T, ⊤)`. Its underlying bijection is `AlgebraicGeometry.schemePointsSectionsEquiv`, see
`schemePointsSectionsMulEquiv_eq_toConv`. -/
noncomputable def schemePointsSectionsMulEquiv (T : Over (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    (T ⟶ (Spec (.of H)).asOver (Spec (.of R))) ≃* WithConv (H →ₐ[R] Γ(T.left, ⊤)) :=
  letI := T.hom.sectionsAlgebra ⊤
  (schemePointsAlgΓMulEquiv H T).trans (algΓSectionsAlgEquiv T).mapValueMulEquiv

variable {H}

/-- The convolution point of `g : T ⟶ Spec H` under `schemePointsSectionsMulEquiv` is the algebra
homomorphism of `g` under `AlgebraicGeometry.schemePointsSectionsEquiv`. -/
theorem schemePointsSectionsMulEquiv_eq_toConv {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    schemePointsSectionsMulEquiv H T g = toConv (schemePointsSectionsEquiv H T g) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [schemePointsSectionsMulEquiv, MulEquiv.trans_apply, AlgEquiv.mapValueMulEquiv_apply,
    AlgHom.mapValue_apply, schemePointsAlgΓMulEquiv_eq_toConv, ofConv_toConv,
    schemePointsSectionsEquiv_eq_comp]

/-- The point of `p : H → Γ(T, ⊤)` under `schemePointsSectionsMulEquiv` is the point of the
underlying algebra homomorphism under `AlgebraicGeometry.schemePointsSectionsEquiv`. -/
theorem schemePointsSectionsMulEquiv_symm_apply {T : Over (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    ∀ p : WithConv (H →ₐ[R] Γ(T.left, ⊤)), (schemePointsSectionsMulEquiv H T).symm p =
      (schemePointsSectionsEquiv H T).symm p.ofConv := by
  let := T.hom.sectionsAlgebra ⊤
  intro p
  rw [MulEquiv.symm_apply_eq, schemePointsSectionsMulEquiv_eq_toConv, Equiv.apply_symm_apply,
    toConv_ofConv]

/-- The algebra homomorphism of a point `g : T ⟶ Spec H` is the pullback of functions along `g`. -/
@[simp]
theorem schemePointsSectionsMulEquiv_apply {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) (x : H) :
    letI := T.hom.sectionsAlgebra ⊤
    (schemePointsSectionsMulEquiv H T g).ofConv x =
      g.left.appTop ((Scheme.ΓSpecIso (.of H)).inv x) := by
  rw [schemePointsSectionsMulEquiv_eq_toConv, ofConv_toConv, schemePointsSectionsEquiv_apply]

/-- The point of an algebra homomorphism `p : H → Γ(T, ⊤)` is the canonical morphism
`T ⟶ Spec Γ(T, ⊤)` followed by `Spec p`. -/
@[simp]
theorem schemePointsSectionsMulEquiv_symm_apply_left {T : Over (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    ∀ p : WithConv (H →ₐ[R] Γ(T.left, ⊤)), ((schemePointsSectionsMulEquiv H T).symm p).left =
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (p.ofConv : H →+* Γ(T.left, ⊤))) := by
  let := T.hom.sectionsAlgebra ⊤
  intro p
  rw [schemePointsSectionsMulEquiv_symm_apply, schemePointsSectionsEquiv_symm_apply_left]

/-- The algebra homomorphism of a point is natural in the test scheme: composing a point with
`f : T ⟶ T'` is composing its algebra homomorphism with the pullback of functions along `f`. -/
theorem schemePointsSectionsMulEquiv_precomp {T T' : Over (Spec (.of R))} (f : T ⟶ T')
    (g : T' ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    letI := T'.hom.sectionsAlgebra ⊤
    (schemePointsSectionsMulEquiv H T (f ≫ g)).ofConv =
      (appLEₐ (U := ⊤) (V := ⊤) f.left (Over.w f) le_top).comp
        (schemePointsSectionsMulEquiv H T' g).ofConv := by
  rw [schemePointsSectionsMulEquiv_eq_toConv, schemePointsSectionsMulEquiv_eq_toConv, ofConv_toConv,
    ofConv_toConv, schemePointsSectionsEquiv_precomp]

/-- The equivalence is contravariantly natural in the bialgebra: composing a point of `Spec K` with
`Spec f`, for a bialgebra homomorphism `f : H → K`, is composing its algebra homomorphism
with `f`. -/
theorem schemePointsSectionsMulEquiv_mapDomain {K : Type u} [CommRing K] [Bialgebra R K]
    {T : Over (Spec (.of R))} (f : H →ₐc[R] K) (g : T ⟶ (Spec (.of K)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    schemePointsSectionsMulEquiv H T
        (g ≫ (Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)).asOver (Spec (.of R))) =
      BialgHom.mapDomain f (schemePointsSectionsMulEquiv K T g) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [schemePointsSectionsMulEquiv_eq_toConv, schemePointsSectionsMulEquiv_eq_toConv,
    schemePointsSectionsEquiv_comp_specMap, BialgHom.mapDomain_apply, ofConv_toConv]

end TauCeti.CommHopfAlgCat
