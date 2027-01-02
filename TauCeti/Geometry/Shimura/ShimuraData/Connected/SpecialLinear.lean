/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.Pure
public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Basic
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.SpecialLinear

/-!
# The connected Shimura datum of `SL₂`

The adjoint group of both `GL₂` and `SL₂` is `PGL₂`. So the standard homomorphism `S → GL₂` over
`ℝ`, `a + b i ↦ [[a, b], [-b, a]]`, defines a connected Shimura datum on `SL₂`: the class of its
composite with `GL₂ → PGL₂`.

No member `h` of this class lifts to a homomorphism `S → SL₂`, and already the cocharacter
`μ_h(z) = h(z, 1)` does not lift to `SL₂` over `ℂ`. Indeed `-1` has order two, so its image in
`SL₂(ℂ)` under a lift would have square `1`. Such an image is `1` or `-1`, and becomes trivial in
`PGL₂(ℂ)`. But the cocharacter of the standard homomorphism sends `-1` to a conjugate of
`diag(-1, 1)`, which is not central. This is why the class of a connected Shimura datum consists of
homomorphisms to the adjoint group. The statement about cocharacters is proved in
`TauCeti.Algebra.AlgebraicGroup.DeligneTorus.SpecialLinear`.

## Main declarations

* `TauCeti.Shimura.ConnectedDatum.sl2`: the connected Shimura datum on `SL₂`.
* `TauCeti.Shimura.ConnectedDatum.map_sl2_X`: its class is that of the standard homomorphism
  `S → GL₂ → PGL₂`.
* `TauCeti.Shimura.ConnectedDatum.not_exists_cocharacter_lift_sl2`: the cocharacter of a member of
  its class does not lift to `SL₂`.
* `TauCeti.Shimura.ConnectedDatum.not_exists_lift_sl2`: no member of its class lifts to `SL₂`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4.
-/

public section

open CategoryTheory
open scoped MatrixGroups

namespace TauCeti

noncomputable section

namespace Shimura.ConnectedDatum

open ProjectiveGeneralLinear (specialLinearCenterQuotientIso
  specialLinearGeneralLinearCenterQuotientIso
  specialLinearCenterQuotientIso_hom_comp_specialLinearGeneralLinearCenterQuotientIso_hom_assoc)
open SpecialLinear (semisimpleCoordinateHopfAlgebra)

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- **The connected Shimura datum on `SL₂`**: the class, under the identity component of
`PGL₂(ℝ)`, of the composite `S → GL₂ → PGL₂` of the standard homomorphism with the projection. -/
def sl2 : ConnectedDatum (semisimpleCoordinateHopfAlgebra ℚ 2) :=
  PureDatum.gl2.toConnected (specialLinearGeneralLinearCenterQuotientIso 2 ℚ) PureDatum.gl2.point

/-- The datum `sl2` is the connected Shimura datum of the base point of the pure datum of
`GL₂`. -/
theorem sl2_eq_toConnected :
    sl2 = PureDatum.gl2.toConnected (specialLinearGeneralLinearCenterQuotientIso 2 ℚ)
      PureDatum.gl2.point :=
  (rfl)

/-- The class of the datum `sl2` is the class of the composite `S → GL₂ → GL₂/Z(GL₂)` of the
standard homomorphism with the projection, read in the adjoint group of `SL₂`. -/
@[simp]
theorem sl2_X :
    sl2.X = ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap (specialLinearGeneralLinearCenterQuotientIso 2 ℚ).hom ≫
        CommHopfAlgCat.baseChangeMap
          (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫
            standardHomRat) :=
  -- The group of the datum `gl2` is `GL₂` by definition (`PureDatum.gl2_G`). A rewrite with
  -- `PureDatum.toConnected_X` does not unfold it, so the two equations are composed as terms.
  (PureDatum.gl2.toConnected_X _ PureDatum.gl2.point).trans
    (congrArg (fun h ↦ ShimuraData.ConnectedConjugacyClass.ofHom (_ ≫ _ ≫ h))
      PureDatum.gl2.coe_point)

/-- The composite `S → GL₂ → GL₂/Z(GL₂)` of the standard homomorphism with the projection, as a
point of the datum `sl2`. -/
def sl2.point : sl2.Point :=
  PureDatum.toConnected.point _ _ _

/-- The base point of `sl2` is the composite `S → GL₂ → GL₂/Z(GL₂)` of the standard homomorphism
with the projection, read in the adjoint group of `SL₂`. -/
@[simp]
theorem sl2.coe_point :
    sl2.point.val =
      CommHopfAlgCat.baseChangeMap (specialLinearGeneralLinearCenterQuotientIso 2 ℚ).hom ≫
        CommHopfAlgCat.baseChangeMap
          (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫
            standardHomRat :=
  -- As in `sl2_X`, the group of the datum `gl2` is `GL₂` by definition.
  (PureDatum.toConnected.coe_point _ _ _).trans
    (congrArg (fun h ↦ _ ≫ _ ≫ h) PureDatum.gl2.coe_point)

/-- The composite `S → GL₂ → PGL₂` over `ℝ`, read through the adjoint group of `SL₂`. -/
private theorem baseChange_comp_standardHomRat_eq :
    ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ) (specialLinearCenterQuotientIso 2 ℚ).hom) ≫
        CommHopfAlgCat.baseChangeMap (specialLinearGeneralLinearCenterQuotientIso 2 ℚ).hom ≫
          CommHopfAlgCat.baseChangeMap
            (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫
              standardHomRat =
      ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ DeligneTorus.standardHom := by
  have hconj := ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp 2 ℚ ℝ
  rw [← Iso.inv_comp_eq] at hconj
  rw [← reassoc_of% hconj, ← standardHomRat_eq_comp_standardHom, Category.assoc]
  refine congrArg _ (Eq.trans ?_ (congrArg ((Fℝ).map · ≫ standardHomRat)
    ((specialLinearCenterQuotientIso_hom_comp_specialLinearGeneralLinearCenterQuotientIso_hom_assoc
      2 ℚ _).trans (ProjectiveGeneralLinear.generalLinearCenterQuotientIso_hom_comp 2 ℚ))))
  -- This is functoriality of `(Fℝ).map φ = baseChangeMap φ`. The lemma
  -- `CommHopfAlgCat.baseChangeFunctor_map` cannot be used to rewrite here, because the group of the
  -- projection is the bundled reductive group `GL₂`, while `standardHomRat` is stated for its
  -- coordinate algebra.
  exact (((Fℝ).map_comp_assoc _ _ _).trans
    (congrArg _ ((Fℝ).map_comp_assoc _ _ standardHomRat))).symm

/-- **The class of the datum `sl2` in `PGL₂`**: under the isomorphism of the adjoint group of `SL₂`
over `ℝ` with `PGL₂`, it is the class of the composite `S → GL₂ → PGL₂` of the standard homomorphism
with the projection. -/
theorem map_sl2_X :
    sl2.X.map ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ) (specialLinearCenterQuotientIso 2 ℚ).hom) =
      ShimuraData.ConnectedConjugacyClass.ofHom
        (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ DeligneTorus.standardHom) := by
  rw [sl2_X, ShimuraData.ConnectedConjugacyClass.map_ofHom, baseChange_comp_standardHomRat_eq]

/-- **The cocharacter of a member of the connected Shimura datum on `SL₂` does not lift to `SL₂`**:
for `x` in the class, the cocharacter `μ_x(z) = x(z, 1)` of the adjoint group over `ℂ` is never the
composite of a cocharacter of `SL₂` over `ℂ` with the projection to the adjoint group. -/
theorem not_exists_cocharacter_lift_sl2 (x : sl2.Point) :
    ¬ ∃ ν : CommHopfAlgCat.baseChange (K := ℂ)
        (CommHopfAlgCat.baseChange (K := ℝ) (semisimpleCoordinateHopfAlgebra ℚ 2).obj.obj) ⟶
          _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ),
      CommHopfAlgCat.baseChangeMap (K := ℂ)
        (CommHopfAlgCat.baseChangeMap (K := ℝ)
          (semisimpleCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι) ≫ ν =
          DeligneTorus.cocharacter x.val := by
  rintro ⟨ν, hν⟩
  -- Read both cocharacters of the adjoint group in `PGL₂`.
  let r := (ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
    CommHopfAlgCat.baseChangeMap (K := ℝ) (specialLinearCenterQuotientIso 2 ℚ).hom
  have hx := congrArg
    (fun X ↦ (ShimuraData.ConjugacyClass.map r X.toConjugacyClass).cocharacterClass)
    (ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mp x.property)
  simp only [← ShimuraData.ConnectedConjugacyClass.toConjugacyClass_map, r, map_sl2_X,
    ShimuraData.ConjugacyClass.map_ofHom,
    ShimuraData.ConnectedConjugacyClass.toConjugacyClass_ofHom,
    ShimuraData.ConjugacyClass.cocharacterClass_ofHom] at hx
  rw [DeligneTorus.cocharacter_comp, ← hν,
    ← (CommHopfAlgCat.baseChangeFunctor (K := ℂ)).map_comp_assoc,
    Category.assoc,
    ProjectiveGeneralLinear.baseChangeMap_specialLinearCenterQuotientIso_hom_comp_centerQuotientι,
    Functor.map_comp_assoc] at hx
  exact DeligneTorus.ofHom_comp_ne_ofHom_cocharacter_conjugationMap_comp_standardHom _ hx

/-- **No member of the class of the connected Shimura datum on `SL₂` lifts to `SL₂`**: a
homomorphism in the class is never the composite of a homomorphism `S → SL₂` over `ℝ` with the
projection to the adjoint group. -/
theorem not_exists_lift_sl2 (x : sl2.Point) :
    ¬ ∃ h : CommHopfAlgCat.baseChange (K := ℝ) (semisimpleCoordinateHopfAlgebra ℚ 2).obj.obj ⟶ S₀,
      CommHopfAlgCat.baseChangeMap (semisimpleCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫ h =
        x.val := fun ⟨h, hh⟩ ↦
  not_exists_cocharacter_lift_sl2 x
    ⟨DeligneTorus.cocharacter h, by rw [← hh, DeligneTorus.cocharacter_comp]⟩

end Shimura.ConnectedDatum

end

end TauCeti
