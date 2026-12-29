/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SpecialLinear
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.Pure
public import TauCeti.Geometry.Shimura.ShimuraData.GL2
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient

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
homomorphisms to the adjoint group.

## Main declarations

* `TauCeti.DeligneTorus.ofHom_baseChangeMap_conjugationMap_comp_ne_ofHom_cocharacter`: the standard
  cocharacter of `PGL₂` over `ℂ` does not lift to `SL₂`.
* `TauCeti.Shimura.ConnectedDatum.sl2`: the connected Shimura datum on `SL₂`.
* `TauCeti.Shimura.ConnectedDatum.sl2_not_exists_cocharacter_lift`: the cocharacter of a member of
  its class does not lift to `SL₂`.
* `TauCeti.Shimura.ConnectedDatum.sl2_not_exists_lift`: no member of its class lifts to `SL₂`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4.
-/

public section

open CategoryTheory
open scoped MatrixGroups

namespace TauCeti

noncomputable section

namespace DeligneTorus

open TauCeti.CommHopfAlgCat (baseChange baseChangeMap)

/-- The image of the complex point `(-1, 1)` under the standard homomorphism is conjugate to
`diag(-1, 1)`, so it is not central. -/
private theorem standardMatrix_mu_neg_one_notMem_center :
    standardMatrix ℂ (mu ℂ (-1)) ∉ Subgroup.center (GL (Fin 2) ℂ) := by
  intro h
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
  have hM := mul_standardMatrix (mu ℂ (-1))
  rw [← hc, complexSplitting_mu] at hM
  have h₀ := congrFun (congrFun hM 0) 1
  have h₁ := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply] at h₀ h₁
  norm_num [h₁] at h₀

/-- **The standard cocharacter of `PGL₂` does not lift to `SL₂`**, nor does any of its conjugates
under `PGL₂(ℂ)`. The standard cocharacter is the cocharacter `μ(z) = h(z, 1)` of the composite `h`
of the standard homomorphism `S → GL₂` with `GL₂ → PGL₂`. It is conjugate to the class of
`diag(z, 1)`, which is not trivial at `z = -1`, whereas a cocharacter which lifts to `SL₂` is. -/
theorem ofHom_baseChangeMap_conjugationMap_comp_ne_ofHom_cocharacter
    (ν : baseChange (K := ℂ) (SpecialLinear.coordinateHopfAlgebra ℝ 2) ⟶
      _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) :
    CocharacterClass.ofHom (baseChangeMap (K := ℂ) (SpecialLinear.conjugationMap 2 ℝ) ≫ ν) ≠
      CocharacterClass.ofHom
        (cocharacter (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom)) := by
  intro heq
  obtain ⟨g, hg⟩ := CocharacterClass.ofHom_eq_ofHom_iff.mp heq
  have hν : Cocharacter.pointsHom ℂ
      (baseChangeMap (K := ℂ) (SpecialLinear.conjugationMap 2 ℝ) ≫ ν).hom (-1) = 1 := by
    apply (AlgHom.baseChangePointsMulEquiv (k := ℝ)).symm.injective
    rw [Cocharacter.pointsHom_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply, CommHopfAlgCat.hom_baseChangeMap,
      BialgHom.baseChangePointsMulEquiv_symm_mapDomain, map_one, ← Cocharacter.pointsHom_apply]
    apply SpecialLinear.mapDomain_conjugationMap_eq_one_of_mul_self_eq_one two_ne_zero
    rw [← map_mul, ← map_mul, neg_mul_neg, one_mul, map_one, map_one]
  have hμ : BialgHom.mapDomain (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom).hom
      (mu ℂ (-1)) = 1 := by
    rw [← baseChangePointsMulEquiv_symm_pointsHom_cocharacter,
      map_eq_one_iff _ (MulEquiv.injective _), ← hg, Cocharacter.pointsHom_apply,
      CommHopfAlgCat.Hom.mapDomain_smul_apply _ g (CommAlgCat.of ℂ ℂ), conj_eq_one_iff,
      ← Cocharacter.pointsHom_apply, hν]
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv, ← standardMatrix_apply,
    ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff] at hμ
  exact standardMatrix_mu_neg_one_notMem_center hμ
/-- **The standard homomorphism to `PGL₂` does not lift to `SL₂`**, nor does any of its conjugates
under `PGL₂(ℝ)`: the composite of a homomorphism `S → SL₂` with `SL₂ → PGL₂` is never conjugate to
the composite of the standard homomorphism `S → GL₂` with `GL₂ → PGL₂`. Indeed the cocharacter of a
lift would lift the standard cocharacter. -/
theorem ofHom_conjugationMap_comp_ne_ofHom_conjugationMap_comp_standardHom
    (h : SpecialLinear.coordinateHopfAlgebra ℝ 2 ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    ShimuraData.ConjugacyClass.ofHom (SpecialLinear.conjugationMap 2 ℝ ≫ h) ≠
      ShimuraData.ConjugacyClass.ofHom
        (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom) := fun heq ↦
  ofHom_baseChangeMap_conjugationMap_comp_ne_ofHom_cocharacter (cocharacter h) <| by
    simpa only [ShimuraData.ConjugacyClass.cocharacterClass_ofHom, cocharacter_comp] using
      congrArg ShimuraData.ConjugacyClass.cocharacterClass heq

end DeligneTorus

namespace Shimura.ConnectedDatum

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- The semisimple rational group `SL₂`. -/
abbrev sl2Group : SemisimpleCommHopfAlgCat.{0} ℚ :=
  ⟨SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ 2,
    SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2⟩

/-- The groups `SL₂` and `GL₂` have the same adjoint group `PGL₂`. -/
def sl2AdjointIso :
    sl2Group.obj.centerQuotient.obj ≅
      (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotient.obj :=
  (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).symm ≪≫
    ProjectiveGeneralLinear.generalLinearCenterQuotientIso 2 ℚ

/-- The isomorphism `sl2AdjointIso` is the one compatible with the projections: preceded by the
identification of the adjoint group of `SL₂` with `PGL₂`, the projection of `GL₂` to its adjoint
group is the conjugation homomorphism `GL₂ → PGL₂`. -/
theorem specialLinearCenterQuotientIso_hom_comp_sl2AdjointIso_hom_comp :
    (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom ≫ sl2AdjointIso.hom ≫
        (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι =
      ProjectiveGeneralLinear.conjugationMap 2 ℚ :=
  (congrArg _ (Category.assoc _ _ _)).trans ((Iso.hom_inv_id_assoc _ _).trans
    (ProjectiveGeneralLinear.generalLinearCenterQuotientIso_hom_comp 2 ℚ))

/-- **The connected Shimura datum on `SL₂`**: the class, under the identity component of
`PGL₂(ℝ)`, of the composite `S → GL₂ → PGL₂` of the standard homomorphism with the projection. -/
def sl2 : ConnectedDatum sl2Group :=
  PureDatum.gl2.toConnected sl2AdjointIso PureDatum.gl2.point

/-- The datum `sl2` is the connected Shimura datum of the base point of the pure datum of
`GL₂`. -/
theorem sl2_eq_toConnected : sl2 = PureDatum.gl2.toConnected sl2AdjointIso PureDatum.gl2.point :=
  (rfl)

/-- The class of the datum `sl2` is the class of the composite `S → GL₂ → GL₂/Z(GL₂)` of the
standard homomorphism with the projection, read in the adjoint group of `SL₂`. -/
theorem sl2_X :
    sl2.X = ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap sl2AdjointIso.hom ≫ CommHopfAlgCat.baseChangeMap
        (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫
          standardHomRat) :=
  (PureDatum.gl2.toConnected_X sl2AdjointIso PureDatum.gl2.point).trans
    (congrArg (fun h ↦ ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap sl2AdjointIso.hom ≫ CommHopfAlgCat.baseChangeMap
        (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫ h))
      PureDatum.gl2.coe_point)

/-- The projection of `SL₂` to its adjoint group, read as the conjugation homomorphism
`SL₂ → PGL₂`. -/
private theorem specialLinearCenterQuotientIso_hom_comp_centerQuotientι :
    (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom ≫
        sl2Group.obj.centerQuotientι =
      SpecialLinear.conjugationMap 2 ℚ ≫
        eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2).symm := by
  rw [← ProjectiveGeneralLinear.specialLinearCenterQuotientIso_hom_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The projection of `SL₂` over `ℝ` to its adjoint group, read as the conjugation homomorphism
`SL₂ → PGL₂` over `ℝ`. -/
private theorem baseChange_comp_centerQuotientι_eq :
    ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ)
          (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom) ≫
        CommHopfAlgCat.baseChangeMap sl2Group.obj.centerQuotientι =
      SpecialLinear.conjugationMap 2 ℝ ≫
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv ≫
          (Fℝ).map (eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2).symm) := by
  have hconj := SpecialLinear.baseChangeMap_conjugationMap_comp 2 ℚ ℝ
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hconj
  rw [← reassoc_of% hconj, Category.assoc]
  exact congrArg _ <| ((Fℝ).map_comp _ _).symm.trans <|
    (congrArg (Fℝ).map specialLinearCenterQuotientIso_hom_comp_centerQuotientι).trans
      ((Fℝ).map_comp _ _)

/-- The composite `S → GL₂ → PGL₂` over `ℝ`, read through the adjoint group of `SL₂`. -/
private theorem baseChange_comp_standardHomRat_eq :
    ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ)
          (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom) ≫
        CommHopfAlgCat.baseChangeMap sl2AdjointIso.hom ≫
          CommHopfAlgCat.baseChangeMap
            (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫
              standardHomRat =
      ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ DeligneTorus.standardHom := by
  have hconj := ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp 2 ℚ ℝ
  rw [← Iso.inv_comp_eq] at hconj
  rw [← reassoc_of% hconj, ← standardHomRat_eq_comp_standardHom, Category.assoc]
  refine congrArg _ (Eq.trans ?_ (congrArg ((Fℝ).map · ≫ standardHomRat)
    specialLinearCenterQuotientIso_hom_comp_sl2AdjointIso_hom_comp))
  exact (((Fℝ).map_comp_assoc _ _ _).trans
    (congrArg _ ((Fℝ).map_comp_assoc _ _ standardHomRat))).symm

/-- **The cocharacter of a member of the connected Shimura datum on `SL₂` does not lift to `SL₂`**:
for `x` in the class, the cocharacter `μ_x(z) = x(z, 1)` of the adjoint group over `ℂ` is never the
composite of a cocharacter of `SL₂` over `ℂ` with the projection to the adjoint group. -/
theorem sl2_not_exists_cocharacter_lift (x : sl2.Point) :
    ¬ ∃ ν : CommHopfAlgCat.baseChange (K := ℂ)
        (CommHopfAlgCat.baseChange (K := ℝ) sl2Group.obj.obj) ⟶
          _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ),
      CommHopfAlgCat.baseChangeMap (K := ℂ)
        (CommHopfAlgCat.baseChangeMap (K := ℝ) sl2Group.obj.centerQuotientι) ≫ ν =
          DeligneTorus.cocharacter x.val := by
  rintro ⟨ν, hν⟩
  -- Read both cocharacters of the adjoint group in `PGL₂`.
  let r := (ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
    CommHopfAlgCat.baseChangeMap (K := ℝ)
      (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom
  have hx := congrArg
    (fun X ↦ (ShimuraData.ConjugacyClass.map r X.toConjugacyClass).cocharacterClass)
    (ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mp x.property)
  simp only [sl2_X, ShimuraData.ConnectedConjugacyClass.toConjugacyClass_ofHom,
    ShimuraData.ConjugacyClass.map_ofHom, r, baseChange_comp_standardHomRat_eq,
    ShimuraData.ConjugacyClass.cocharacterClass_ofHom] at hx
  rw [DeligneTorus.cocharacter_comp, ← hν, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← CommHopfAlgCat.baseChangeFunctor_map, ← Functor.map_comp_assoc,
    baseChange_comp_centerQuotientι_eq, Functor.map_comp_assoc] at hx
  exact DeligneTorus.ofHom_baseChangeMap_conjugationMap_comp_ne_ofHom_cocharacter _ hx

/-- **No member of the class of the connected Shimura datum on `SL₂` lifts to `SL₂`**: a
homomorphism in the class is never the composite of a homomorphism `S → SL₂` over `ℝ` with the
projection to the adjoint group. -/
theorem sl2_not_exists_lift (x : sl2.Point) :
    ¬ ∃ h : CommHopfAlgCat.baseChange (K := ℝ) sl2Group.obj.obj ⟶ S₀,
      CommHopfAlgCat.baseChangeMap sl2Group.obj.centerQuotientι ≫ h = x.val := fun ⟨h, hh⟩ ↦
  sl2_not_exists_cocharacter_lift x
    ⟨DeligneTorus.cocharacter h, by rw [← hh, DeligneTorus.cocharacter_comp]⟩

end Shimura.ConnectedDatum

end

end TauCeti
