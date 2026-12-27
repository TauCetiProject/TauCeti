/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Testing elliptic moduli invariants

Over any base scheme, natural invariants of elliptic curves are determined by their values on the
curves given by Weierstrass equations over affine schemes (`invariant_ext_of_weierstrassCurve`).

Over a reduced ring they are determined on reduced bases (`invariant_ext_of_isReduced`), or just
on algebraically closed fields (`invariant_ext_of_isAlgClosed`). This extends a factorization
through the coarse space to arbitrary bases, including non-reduced schemes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllObj

open WeierstrassCurve
universe u

/-- The object over an affine open chart maps to the original family by the pointed model
isomorphism followed by restriction to the chart. -/
private noncomputable def chartArrow {B : Scheme.{u}} (X : EllObj B)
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

private theorem chartArrow_base {B : Scheme.{u}} (X : EllObj B)
    (c : PointedWeierstrassChart X.curve.structureMap X.curve.zero) :
    (chartArrow X c).base = c.baseIso.inv ≫ c.baseMap :=
  rfl

/-- Two natural invariants with values in any scheme agree on all families if they agree on the
elliptic curves of Weierstrass equations over affine schemes. -/
theorem invariant_ext_of_weierstrassCurve {B T : Scheme.{u}} (t t' : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (ht' : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t' X = t' W)
    (h : ∀ (R : Type u) [CommRing R] (b : Spec (.of R) ⟶ B) (W : WeierstrassCurve R)
      [W.IsElliptic], t ⟨_, b, W.toEllipticCurveGeom⟩ = t' ⟨_, b, W.toEllipticCurveGeom⟩)
    (X : EllObj B) : t X = t' X := by
  obtain ⟨A⟩ := X.curve.localModel
  apply A.openCover.hom_ext
  intro i
  let c := A.chart i
  have hm := ht (chartArrow X c)
  have hm' := ht' (chartArrow X c)
  rw [chartArrow_base] at hm hm'
  apply (cancel_epi c.baseIso.inv).mp
  dsimp only [PointedWeierstrassAtlas.openCover_X, PointedWeierstrassAtlas.openCover_f]
  rw [← Category.assoc, ← Category.assoc]
  exact hm.trans ((h _ _ _).trans hm'.symm)

variable {k : Type u} [CommRing k] [IsReduced k] {T : Scheme.{u}}

local notation "B" => Spec (CommRingCat.of k)

/-- Two natural invariants with values in any scheme agree on all families if they
agree on elliptic curves over reduced bases. -/
theorem invariant_ext_of_isReduced (t t' : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (ht' : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t' X = t' W)
    (hr : ∀ (X : EllObj B), IsReduced X.base → t X = t' X) (X : EllObj B) :
    t X = t' X := by
  refine invariant_ext_of_weierstrassCurve t t' ht ht' (fun R _ b W _ ↦ ?_) X
  obtain ⟨D, _, _, _, V, _, f, rfl, hf⟩ := W.exists_isReduced_map_eq (Spec.preimage b).hom
  let Y : EllObj B := ⟨Spec (.of D), Spec.map (CommRingCat.ofHom (algebraMap k D)),
    V.toEllipticCurveGeom⟩
  have hb : Spec.map (CommRingCat.ofHom f) ≫ Y.structureMap = b := by
    rw [← Spec.map_comp, ← Spec.map_preimage b]
    exact congrArg Spec.map (CommRingCat.hom_ext hf)
  let m := V.mapEllObjHom Y.structureMap f
  rw [← hb]
  exact (ht m).symm.trans ((congrArg (m.base ≫ ·) (hr Y (inferInstanceAs
    (IsReduced (Spec (.of D)))))).trans (ht' m))

/-- A natural invariant of elliptic curves with values in any scheme is determined
on every family by its values over algebraically closed fields. -/
theorem invariant_ext_of_isAlgClosed (t t' : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (ht' : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t' X = t' W)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B)
      (E : EllipticCurveGeom (Spec (.of K))),
      t ⟨_, b, E⟩ = t' ⟨_, b, E⟩) (X : EllObj B) : t X = t' X := by
  apply invariant_ext_of_isReduced t t' ht ht' _ X
  intro Y hY
  apply Scheme.Hom.ext_of_fromSpecAlgebraicClosure_eq
  intro y
  let g := Y.base.fromSpecAlgebraicClosure y
  have hm := comp_invariant_baseChange t ht Y.curve g (s := Y.structureMap) rfl
  have hm' := comp_invariant_baseChange t' ht' Y.curve g (s := Y.structureMap) rfl
  exact hm.trans ((h (AlgebraicClosure (Y.base.residueField y)) _ _).trans hm'.symm)

end TauCeti.AlgebraicGeometry.EllObj
