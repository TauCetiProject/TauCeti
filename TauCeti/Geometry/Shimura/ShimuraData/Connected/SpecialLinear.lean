/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SpecialLinear
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.Pure
public import TauCeti.Geometry.Shimura.ShimuraData.GL2
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution

/-!
# The connected Shimura datum of `SL₂`

The adjoint group of both `GL₂` and `SL₂` is `PGL₂`. So the standard homomorphism `S → GL₂` over
`ℝ`, `a + b i ↦ [[a, b], [-b, a]]`, defines a connected Shimura datum on `SL₂`: the class of its
composite with `GL₂ → PGL₂`.

No member of this class lifts to a homomorphism `S → SL₂`. Consider the complex point `s` of `S`
with coordinates `(-1, 1)`. It has order two, so its image in `SL₂(ℂ)` under a lift would have
square `1`. Such an image is `1` or `-1`, and becomes trivial in `PGL₂(ℂ)`. But the standard
homomorphism sends `s` to a conjugate of `diag(-1, 1)`, which is not central. This is why the class
of a connected Shimura datum consists of homomorphisms to the adjoint group.

## Main declarations

* `TauCeti.Shimura.ConnectedDatum.sl2`: the connected Shimura datum on `SL₂`.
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

/-- The complex point of the Deligne torus with coordinates `(-1, 1)`. It has order two. -/
private def signPoint : WithConv (S →ₐ[ℝ] ℂ) :=
  (complexSplitting ℂ).symm (-1, 1)

private theorem signPoint_mul_self : signPoint * signPoint = 1 := by
  rw [signPoint, ← map_mul, Prod.mk_mul_mk, neg_mul_neg, one_mul, Prod.mk_one_one, map_one]

/-- The image of `signPoint` under the standard homomorphism is conjugate to `diag(-1, 1)`, so it
is not central. -/
private theorem standardMatrix_signPoint_notMem_center :
    standardMatrix ℂ signPoint ∉ Subgroup.center (GL (Fin 2) ℂ) := by
  intro h
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
  have hM := mul_standardMatrix signPoint
  rw [← hc, signPoint, MulEquiv.apply_symm_apply] at hM
  have h₀ := congrFun (congrFun hM 0) 1
  have h₁ := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply] at h₀ h₁
  norm_num [h₁] at h₀

/-- **The standard homomorphism to `PGL₂` does not lift to `SL₂`**, nor does any of its conjugates
under `PGL₂(ℝ)`: the composite of a homomorphism `S → SL₂` with `SL₂ → PGL₂` is never conjugate to
the composite of the standard homomorphism `S → GL₂` with `GL₂ → PGL₂`. -/
theorem ofHom_conjugationMap_comp_ne_ofHom_conjugationMap_comp_standardHom
    (h : SpecialLinear.coordinateHopfAlgebra ℝ 2 ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    ShimuraData.ConjugacyClass.ofHom (SpecialLinear.conjugationMap 2 ℝ ≫ h) ≠
      ShimuraData.ConjugacyClass.ofHom
        (ProjectiveGeneralLinear.conjugationMap 2 ℝ ≫ standardHom) := by
  intro heq
  obtain ⟨g, hg⟩ := ShimuraData.ConjugacyClass.ofHom_eq_ofHom_iff.mp heq
  let A : SL(2, ℂ) := SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2
    (BialgHom.mapDomain h.hom signPoint)
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul, signPoint_mul_self, map_one,
      map_one, Matrix.SpecialLinearGroup.coe_one]
  -- The matrix `A` is `1` or `-1`, so its image in `PGL₂(ℂ)` is trivial.
  have hcenter : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) ℂ) := by
    refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ?_
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    rcases (Matrix.det_eq_one_iff_of_mul_self_eq_one_fin_two hA two_ne_zero).mp A.det_coe with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨-1, by rw [h, map_neg, map_one]⟩
  have hl : BialgHom.mapDomain (SpecialLinear.conjugationMap 2 ℝ ≫ h).hom signPoint = 1 := by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      SpecialLinear.mapDomain_conjugationMap]
    exact (ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff 2).mpr hcenter
  rw [← hg, CommHopfAlgCat.Hom.mapDomain_smul_apply _ g (CommAlgCat.of ℝ ℂ), conj_eq_one_iff,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv, ← standardMatrix_apply] at hl
  exact standardMatrix_signPoint_notMem_center
    ((ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff 2).mp hl)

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

/-- A homomorphism to the adjoint group of `SL₂` over `ℝ` which lifts to `SL₂`, read in `PGL₂`. -/
private theorem baseChange_comp_centerQuotientι_eq
    (h : CommHopfAlgCat.baseChange (K := ℝ) sl2Group.obj.obj ⟶ S₀) :
    ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ)
          (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom) ≫
        CommHopfAlgCat.baseChangeMap sl2Group.obj.centerQuotientι ≫ h =
      SpecialLinear.conjugationMap 2 ℝ ≫
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv ≫
          (Fℝ).map (eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2).symm) ≫ h := by
  have hconj := SpecialLinear.baseChangeMap_conjugationMap_comp 2 ℚ ℝ
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hconj
  rw [← reassoc_of% hconj, Category.assoc]
  exact congrArg _ <| ((Fℝ).map_comp_assoc _ _ h).symm.trans <|
    (congrArg ((Fℝ).map · ≫ h) specialLinearCenterQuotientIso_hom_comp_centerQuotientι).trans
      ((Fℝ).map_comp_assoc _ _ h)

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

/-- **No member of the class of the connected Shimura datum on `SL₂` lifts to `SL₂`**: a
homomorphism in the class is never the composite of a homomorphism `S → SL₂` over `ℝ` with the
projection to the adjoint group. -/
theorem sl2_not_exists_lift (x : sl2.Point) :
    ¬ ∃ h : CommHopfAlgCat.baseChange (K := ℝ) sl2Group.obj.obj ⟶ S₀,
      CommHopfAlgCat.baseChangeMap sl2Group.obj.centerQuotientι ≫ h = x.val := by
  rintro ⟨h, hh⟩
  -- Read both homomorphisms to the adjoint group in `PGL₂` over `ℝ`.
  let r := (ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso 2 ℚ ℝ).inv ≫
    CommHopfAlgCat.baseChangeMap (K := ℝ)
      (ProjectiveGeneralLinear.specialLinearCenterQuotientIso 2 ℚ).hom
  have hx := congrArg (fun X ↦ ShimuraData.ConjugacyClass.map r X.toConjugacyClass)
    (ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mp x.property)
  rw [← hh, sl2_X,
    ShimuraData.ConnectedConjugacyClass.toConjugacyClass_ofHom,
    ShimuraData.ConnectedConjugacyClass.toConjugacyClass_ofHom,
    ShimuraData.ConjugacyClass.map_ofHom, ShimuraData.ConjugacyClass.map_ofHom,
    baseChange_comp_centerQuotientι_eq, baseChange_comp_standardHomRat_eq] at hx
  exact DeligneTorus.ofHom_conjugationMap_comp_ne_ofHom_conjugationMap_comp_standardHom _ hx

end Shimura.ConnectedDatum

end

end TauCeti
