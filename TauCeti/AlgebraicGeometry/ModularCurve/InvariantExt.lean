/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Scheme.ResidueFieldExt
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Testing rational elliptic moduli invariants on reduced bases

A Weierstrass equation over a rational ring specializes from the universal elliptic equation
over the reduced rational coefficient ring with the discriminant inverted. Consequently two
natural invariants that agree on reduced bases agree on every rational scheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllObj

open WeierstrassCurve
local notation "Qpt" => Spec (CommRingCat.of ℚ)

private theorem exists_reduced_weierstrass_model {R : Type} [CommRing R] (a : ℚ →+* R)
    (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ (D : Type) (_ : CommRing D) (_ : IsReduced D) (_ : Algebra ℚ D)
      (V : WeierstrassCurve D) (_ : V.IsElliptic) (f : D →+* R), V.map f = W := by
  let A := MvPolynomial Coeff ℚ
  let ι := MvPolynomial.map (σ := Coeff) (Int.castRingHom ℚ)
  let V : WeierstrassCurve A := (Universal.curve : WeierstrassCurve _).map ι
  let ev : A →+* R := MvPolynomial.eval₂Hom a (fun i ↦ W.specialize (MvPolynomial.X i))
  have hcomp : ev.comp ι = W.specialize := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    change MvPolynomial.eval₂Hom a _ ((MvPolynomial.map _) (MvPolynomial.X i)) = _
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have hW : V.map ev = W :=
    ((Universal.curve : WeierstrassCurve _).map_map ι ev).trans
      ((congrArg (WeierstrassCurve.map (Universal.curve : WeierstrassCurve _)) hcomp).trans
        W.map_specialize)
  let D := Localization.Away V.Δ
  have hu : IsUnit (ev V.Δ) := by rw [← map_Δ, hW]; exact W.isUnit_Δ
  let f : D →+* R := IsLocalization.Away.lift V.Δ (g := ev) hu
  let j := algebraMap A D
  have : (V.map j).IsElliptic := ⟨(V.map_Δ j).symm ▸
    (IsLocalization.Away.algebraMap_isUnit (S := D) V.Δ)⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, V.map j, inferInstance, f, ?_⟩
  exact (V.map_map j f).trans ((congrArg (WeierstrassCurve.map V)
    (show f.comp j = ev from IsLocalization.Away.lift_comp ..)).trans hW)

variable {B T : Scheme.{0}}

/-- The object over an affine open chart maps to the original family by the pointed model
isomorphism followed by restriction to the chart. -/
private noncomputable def chartArrow (X : EllObj B)
    (c : PointedWeierstrassChart X.curve.structureMap X.curve.zero) :
    (⟨Spec c.ring, (c.baseIso.inv ≫ c.baseMap) ≫ X.structureMap,
      c.equation.toEllipticCurveGeom⟩ : EllObj B) ⟶ X where
  base := c.baseIso.inv ≫ c.baseMap
  base_structureMap := rfl
  total := c.equation.toEllipticCurveGeomIso.hom ≫ c.modelIso.inv ≫ c.toTotal
  isPullback := c.isPullback_modelIso_inv_toTotal.of_iso c.equation.toEllipticCurveGeomIso.symm
    (.refl _) (.refl _) (.refl _) (by simp) (by simp [Iso.eq_inv_comp]) (by simp) (by simp)
  zero_total := (c.equation.zero_toEllipticCurveGeomIso_hom_assoc _).trans
    c.projModelZero_modelIso_inv_toTotal

/-- Two natural invariants with values in any scheme agree on all rational families if they
agree on elliptic curves over reduced rational bases. -/
theorem invariant_ext_of_reduced {T : Scheme.{0}} (t t' : ∀ X : EllObj Qpt, X.base ⟶ T)
    (ht : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t X = t W)
    (ht' : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t' X = t' W)
    (hr : ∀ (X : EllObj Qpt), IsReduced X.base → t X = t' X) (X : EllObj Qpt) :
    t X = t' X := by
  have hmodel {R : Type} [CommRing R] (b : Spec (.of R) ⟶ Qpt) (W : WeierstrassCurve R)
      [W.IsElliptic] : t ⟨_, b, W.toEllipticCurveGeom⟩ = t' ⟨_, b, W.toEllipticCurveGeom⟩ := by
    obtain ⟨D, _, _, _, V, _, f, rfl⟩ := exists_reduced_weierstrass_model (Spec.preimage b).hom W
    let Y : EllObj Qpt := ⟨Spec (.of D), Spec.map (CommRingCat.ofHom (algebraMap ℚ D)),
      V.toEllipticCurveGeom⟩
    let Z : EllObj Qpt := ⟨_, b, (V.map f).toEllipticCurveGeom⟩
    let m : Z ⟶ Y := {
      base := Spec.map (CommRingCat.ofHom f)
      base_structureMap := by
        apply Spec.preimage_injective
        apply CommRingCat.hom_ext
        exact Subsingleton.elim _ _
      total := (V.map f).toEllipticCurveGeomIso.hom ≫ V.projModelBaseChange f ≫
        V.toEllipticCurveGeomIso.inv
      isPullback := V.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f
      zero_total := V.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f }
    exact (ht m).symm.trans ((congrArg (m.base ≫ ·) (hr Y (inferInstanceAs
      (IsReduced (Spec (.of D)))))).trans (ht' m))
  obtain ⟨A⟩ := X.curve.localModel
  apply A.openCover.hom_ext
  intro i
  let c := A.chart i
  let m := chartArrow X c
  apply (cancel_epi c.baseIso.inv).mp
  change c.baseIso.inv ≫ c.baseMap ≫ t X = c.baseIso.inv ≫ c.baseMap ≫ t' X
  rw [← Category.assoc, ← Category.assoc]
  exact (ht m).trans ((hmodel _ _).trans (ht' m).symm)

/-- A natural invariant of rational elliptic curves with values in any scheme is determined
on every family by its values over algebraically closed fields. -/
theorem invariant_ext_of_isAlgClosed {T : Scheme.{0}} (t t' : ∀ X : EllObj Qpt, X.base ⟶ T)
    (ht : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t X = t W)
    (ht' : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t' X = t' W)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (b : Spec (.of k) ⟶ Qpt)
      (E : EllipticCurveGeom (Spec (.of k))),
      t ⟨_, b, E⟩ = t' ⟨_, b, E⟩) (X : EllObj Qpt) : t X = t' X := by
  apply invariant_ext_of_reduced t t' ht ht' _ X
  intro Y hY
  apply Scheme.Hom.ext_of_residueField
  intro y
  let k := Y.base.residueField y
  let l := AlgebraicClosure k
  let v := Spec.map (CommRingCat.ofHom (algebraMap k l))
  have := Scheme.Hom.epi_of_codomain_Spec_field v
  apply (cancel_epi v).mp
  let g := v ≫ Y.base.fromSpecResidueField y
  let Z : EllObj Qpt := ⟨Spec (.of l), g ≫ Y.structureMap, Y.curve.baseChange g⟩
  let m : Z ⟶ Y := {
    base := g
    base_structureMap := rfl
    total := (Y.curve.baseChangeIso g).hom ≫ pullback.fst _ _
    isPullback := Y.curve.isPullback_baseChange g
    zero_total := (Y.curve.zero_baseChangeIso_hom_assoc g _).trans (pullbackSection_fst _ _ _ _) }
  change v ≫ Y.base.fromSpecResidueField y ≫ t Y = v ≫ Y.base.fromSpecResidueField y ≫ t' Y
  rw [← Category.assoc, ← Category.assoc]
  exact (ht m).trans ((h l _ _).trans (ht' m).symm)

end TauCeti.AlgebraicGeometry.EllObj
