/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Points
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Basic
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.Algebra.Module.ZMod.Val
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.FieldPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# Multiplicative level over a separably closed field

For positive invertible level, a closed immersion of group schemes `μ_N ↪ E[N]` over
a separably closed field is determined by the induced injection on rational points.
For an elliptic Weierstrass equation, `WeierstrassCurve.multiplicativeLevelPointsEquiv`
identifies the level structures with embeddings of the group of roots of unity into the
point group.

For a unit `a` modulo `N`, the diamond operator precomposes the embedding with the power
map `ζ ↦ ζ^a`. Pullback along a change of variables transports the marked points by the
inverse coordinate change. These comparisons include levels one through three.

This describes the geometric fibre to be counted in the rank formula. The count and the
relative representability of the level problem are separate questions.

## References

* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96, for multiplicative level structures.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open scoped MonObj

universe u

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem

variable {F : Type u} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

variable [DecidableEq F] {N : ℕ} [NeZero N] [IsSepClosed F] (hN : (N : F) ≠ 0)

/-- Multiplicative levels on an elliptic Weierstrass equation over a separably closed field
at invertible level are precisely embeddings of the roots of unity into its group of points. -/
noncomputable def multiplicativeLevelPointsEquiv :
    (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj) ≃
      {m : Additive (rootsOfUnity N F) →+ W.toAffine.Point // Function.Injective m} := by
  have : Etale (GroupScheme.mu (Spec (.of F)) N).X.hom := by
    rw [GroupScheme.etale_diagonalizable_iff, Nat.card_ulift, Nat.card_zmod,
      Scheme.isInvertibleOn_Spec_iff]
    exact isUnit_iff_ne_zero.mpr hN
  have := W.toEllipticCurveGeom.etale_torsion_hom (n := N) (by simpa using hN)
  let e := GroupScheme.muPointsMulEquiv F N
  let d := W.toEllipticCurveGeomTorsionPointsMulEquiv N
  -- Keep G itself as the underlying object so that its monoid structure is inferred.
  -- Bundling just the structure map with ofHom would replace G by Over.mk G.hom.
  let bundle (G : Over (Spec (.of F))) [IsFinite G.hom] [Etale G.hom] :
      FiniteEtaleScheme (Spec (.of F)) :=
    ⟨G, (finiteEtaleSchemeProperty_iff G).mpr ⟨inferInstance, inferInstance⟩⟩
  let X := bundle (GroupScheme.mu (Spec (.of F)) N).X
  let Y := bundle (W.toEllipticCurveGeom.torsion N).X
  refine (multiplicativeLevelEquiv W.toEllObj).trans
    ((FiniteEtaleScheme.closedImmersionEquiv X Y).trans ?_)
  let b := AddMonoidHom.torsionByEquiv (B := W.toAffine.Point)
    (nsmul_additive_rootsOfUnity_eq_zero (M := F) N)
  refine Equiv.subtypeEquiv ((e.monoidHomCongrLeftEquiv).trans
    (d.monoidHomCongrRightEquiv.trans (MonoidHom.toAdditiveLeft.trans b))) ?_
  intro f
  -- Passing from torsion points to all points postcomposes with the subgroup inclusion.
  have hb (k : Additive (rootsOfUnity N F) →+ AddSubgroup.torsionBy W.toAffine.Point N) :
      ⇑(b k) = Subtype.val ∘ k :=
    funext fun x ↦ AddMonoidHom.torsionByEquiv_apply _ k x
  simp only [Equiv.trans_apply, hb, Subtype.val_injective.of_comp_iff,
    MonoidHom.coe_toAdditiveLeft, MulEquiv.monoidHomCongrLeftEquiv_apply,
    MulEquiv.monoidHomCongrRightEquiv_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    EquivLike.comp_injective, EquivLike.injective_comp]

/-- Evaluation sends a root to the corresponding section followed by the immersion
and the torsion inclusion. -/
theorem multiplicativeLevelPointsEquiv_apply
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj))
    (ξ : Additive (rootsOfUnity N F)) :
    (W.multiplicativeLevelPointsEquiv hN α).val ξ =
      (W.toEllipticCurveGeomPointsMulEquiv
        (((GroupScheme.muPointsMulEquiv F N).symm ξ.toMul ≫
          (multiplicativeLevelEquiv W.toEllObj α).val) ≫
            W.toEllipticCurveGeom.torsionι N)).toAdd := by
  rw [← toAdd_toEllipticCurveGeomTorsionPointsMulEquiv]
  simp only [multiplicativeLevelPointsEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    AddMonoidHom.torsionByEquiv_apply, MonoidHom.toAdditiveLeft_apply_apply,
    MulEquiv.monoidHomCongrRightEquiv_apply, MulEquiv.monoidHomCongrLeftEquiv_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  apply congrArg (fun y ↦ (W.toEllipticCurveGeomTorsionPointsMulEquiv N y).toAdd.val)
  apply FiniteEtaleScheme.closedImmersionEquiv_apply

/-- Pulling a marking back along the power map gives the multiplicative diamond. -/
@[simp↓]
theorem multiplicativeLevelPointsEquiv_multiplicativeLevelDiamond_asIso_hom_app (a : (ZMod N)ˣ)
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj))
    (ξ : Additive (rootsOfUnity N F)) :
    (W.multiplicativeLevelPointsEquiv hN
      ((multiplicativeLevelDiamond (Spec (.of F)) N a).asIso.hom.app (op W.toEllObj) α)).val ξ =
      (W.multiplicativeLevelPointsEquiv hN α).val (a • ξ) := by
  rw [multiplicativeLevelDiamond_asIso_hom, multiplicativeLevelPointsEquiv_apply,
    multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app]
  simp only [multiplicativeLevelPointsEquiv_apply, Units.smul_def, ZMod.smul_eq_val_nsmul,
    toMul_nsmul, GroupScheme.muPointsMulEquiv_symm_pow, Category.assoc]

/-- The immersion associated to an embedding takes each section to the prescribed point
of the elliptic curve. -/
@[simp↓]
theorem toAdd_toEllipticCurveGeomPointsMulEquiv_multiplicativeLevelPointsEquiv_symm
    (m : {m : Additive (rootsOfUnity N F) →+ W.toAffine.Point // Function.Injective m})
    (ξ : Additive (rootsOfUnity N F)) :
    (W.toEllipticCurveGeomPointsMulEquiv
      (((GroupScheme.muPointsMulEquiv F N).symm ξ.toMul ≫
        (multiplicativeLevelEquiv W.toEllObj
          ((W.multiplicativeLevelPointsEquiv hN).symm m)).val) ≫
          W.toEllipticCurveGeom.torsionι N)).toAdd = m.val ξ := by
  rw [← multiplicativeLevelPointsEquiv_apply W hN, Equiv.apply_symm_apply]

/-- The projective section of a marked point is obtained by evaluating the immersion
on the corresponding root. -/
theorem projModelPointsEquiv_symm_multiplicativeLevelPointsEquiv
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj))
    (ξ : Additive (rootsOfUnity N F)) :
    (W.projModelPointsEquiv.symm ((W.multiplicativeLevelPointsEquiv hN α).val ξ)).val =
      ((GroupScheme.muPointsMulEquiv F N).symm ξ.toMul).left ≫
        (multiplicativeLevelEquiv W.toEllObj α).val.left ≫
        (W.toEllipticCurveGeom.torsionι N).left ≫ W.toEllipticCurveGeomIso.hom := by
  rw [multiplicativeLevelPointsEquiv_apply, toAdd_toEllipticCurveGeomPointsMulEquiv,
    Equiv.symm_apply_apply]
  simp only [Over.comp_left, Category.assoc]

/-- A change of variables carries the points of the pulled-back immersion to the
original marked points. -/
@[simp]
theorem equivVariableChange_multiplicativeLevelPointsEquiv_map (C : VariableChange F)
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj))
    (ξ : Additive (rootsOfUnity N F)) :
    Affine.Point.equivVariableChange W C
      (((C • W).multiplicativeLevelPointsEquiv hN ((multiplicativeLevel (Spec (.of F)) N).map
        (W.toEllObjVariableChangeIso C).hom.op α)).val ξ) =
      (W.multiplicativeLevelPointsEquiv hN α).val ξ := by
  apply W.projModelPointsEquiv.symm.injective
  apply Subtype.ext
  rw [← projModelPointsEquiv_symm_projModelVariableChangeIso_hom,
    projModelPointsEquiv_symm_multiplicativeLevelPointsEquiv,
    projModelPointsEquiv_symm_multiplicativeLevelPointsEquiv,
    multiplicativeLevelEquiv_map]
  simp only [Category.assoc, ← toEllObjVariableChangeIso_hom_total,
    EllipticCurveGeom.muHomPullback_left_torsionι_assoc, EllObj.Hom.toEllObj_hom_base,
    GroupScheme.diagonalizableBaseChangeMap_id, Category.id_comp]

end WeierstrassCurve
