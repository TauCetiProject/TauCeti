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
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.PrimitiveRoot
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

Over any field with a primitive `N`-th root of unity `ζ`, evaluation at `ζ` identifies the level
structures with the points of exact order `N`
(`WeierstrassCurve.multiplicativeLevelEquivExactOrder`), and the diamond operator of `a` multiplies
the point by `a`.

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
      {m : Additive (rootsOfUnity N F) →+ W.toAffine.Point // Function.Injective m} :=
  have := GroupScheme.etale_mu_of_ne_zero hN
  have := W.toEllipticCurveGeom.etale_torsion_hom (n := N)
    (by simpa only [Int.cast_natCast] using hN)
  (multiplicativeLevelEquiv W.toEllObj).trans <|
    (FiniteEtaleScheme.closedImmersionEquiv
      (FiniteEtaleScheme.ofOver (GroupScheme.mu (Spec (.of F)) N).X)
      (FiniteEtaleScheme.ofOver (W.toEllipticCurveGeom.torsion N).X)).trans <|
    Equiv.subtypeEquiv
      ((GroupScheme.muPointsMulEquiv F N).monoidHomCongrLeftEquiv.trans <|
        (W.toEllipticCurveGeomTorsionPointsMulEquiv N).monoidHomCongrRightEquiv.trans <|
        MonoidHom.toAdditiveLeft.trans <|
        AddMonoidHom.torsionByEquiv (nsmul_additive_rootsOfUnity_eq_zero (M := F) N))
      fun _ ↦ by
        -- Forgetting torsion postcomposes with the injective subgroup inclusion.
        simp only [Equiv.trans_apply]
        rw [funext (AddMonoidHom.torsionByEquiv_apply _ _)]
        simp only [← Function.comp_def, Subtype.val_injective.of_comp_iff,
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
  -- The forward map ends with the torsion inclusion applied to the transported homomorphism.
  refine (AddMonoidHom.torsionByEquiv_apply _ _ ξ).trans ?_
  simp only [Equiv.toFun_as_coe, MonoidHom.toAdditiveLeft_apply_apply,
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

omit [DecidableEq F] [IsSepClosed F] in
-- On the projective models, a change of variables carries the value of the pulled-back immersion at
-- a point `s` of `μ_N` to the value of the original immersion at `s`.
private theorem comp_multiplicativeLevelEquiv_map_comp_projModelVariableChangeIso_hom
    (C : VariableChange F) (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj))
    {Z : Scheme.{u}} (s : Z ⟶ (GroupScheme.mu (Spec (.of F)) N).X.left) :
    (s ≫ (multiplicativeLevelEquiv (C • W).toEllObj ((multiplicativeLevel (Spec (.of F)) N).map
        (W.toEllObjVariableChangeIso C).hom.op α)).val.left ≫
      ((C • W).toEllipticCurveGeom.torsionι N).left ≫ (C • W).toEllipticCurveGeomIso.hom) ≫
        (W.projModelVariableChangeIso C).hom =
      s ≫ (multiplicativeLevelEquiv W.toEllObj α).val.left ≫
        (W.toEllipticCurveGeom.torsionι N).left ≫ W.toEllipticCurveGeomIso.hom := by
  rw [multiplicativeLevelEquiv_map]
  simp only [Category.assoc, ← toEllObjVariableChangeIso_hom_total,
    EllipticCurveGeom.muHomPullback_left_torsionι_assoc, EllObj.Hom.toEllObj_hom_base,
    GroupScheme.diagonalizableBaseChangeMap_id, Category.id_comp]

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
    comp_multiplicativeLevelEquiv_map_comp_projModelVariableChangeIso_hom]

/-! ### Evaluation at a primitive root of unity -/

section PrimitiveRoot

omit [IsSepClosed F]

variable {ζ : F} (hζ : IsPrimitiveRoot ζ N)

/-- **Multiplicative levels as points of exact order `N`.** Over a field with a primitive `N`-th
root of unity `ζ`, evaluation at `ζ` identifies the multiplicative level structures on an elliptic
Weierstrass equation with its points of exact order `N`. -/
noncomputable def multiplicativeLevelEquivExactOrder :
    (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj) ≃
      {P : W.toAffine.Point // addOrderOf P = N} :=
  (((multiplicativeLevelIsoGammaOne hζ.isPrimitiveSection).app (op W.toEllObj)).toEquiv.trans
    (gammaOneEquiv W.toEllObj)).trans <|
    (W.toEllipticCurveGeomPointsMulEquiv.toEquiv.trans Multiplicative.toAdd).subtypeEquiv
      fun P ↦ by
        rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
            hζ.isPrimitiveSection.natCast_residueField_ne_zero,
          EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
          ← W.toEllipticCurveGeomPointsMulEquiv.orderOf_eq, ← orderOf_ofAdd_eq_addOrderOf]
        simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ofAdd_toAdd]

/-- `multiplicativeLevelEquivExactOrder` evaluates the immersion `μ_N ↪ E[N]` at `ζ`. -/
theorem toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    W.toEllipticCurveGeomPointsMulEquiv.symm
        (.ofAdd (W.multiplicativeLevelEquivExactOrder hζ α).val) =
      (GroupScheme.muPointsMulEquiv F N).symm hζ.toRootsOfUnity ≫
        (multiplicativeLevelEquiv W.toEllObj α).val ≫ W.toEllipticCurveGeom.torsionι N := by
  have h := gammaOneEquiv_multiplicativeLevelIsoGammaOne_hom_app hζ.isPrimitiveSection
    W.toEllObj α
  rw [toEllObj_structureMap, GroupScheme.muSectionPullback_id] at h
  rw [← h, MulEquiv.symm_apply_eq]
  simp only [multiplicativeLevelEquivExactOrder, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ofAdd_toAdd, Iso.toEquiv_fun, Iso.app_hom]

/-- The projective section of the value at `ζ` is obtained by evaluating the immersion at `ζ`. -/
theorem projModelPointsEquiv_symm_multiplicativeLevelEquivExactOrder
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    (W.projModelPointsEquiv.symm (W.multiplicativeLevelEquivExactOrder hζ α).val).val =
      ((GroupScheme.muPointsMulEquiv F N).symm hζ.toRootsOfUnity).left ≫
        (multiplicativeLevelEquiv W.toEllObj α).val.left ≫
        (W.toEllipticCurveGeom.torsionι N).left ≫ W.toEllipticCurveGeomIso.hom := by
  rw [← cancel_mono W.toEllipticCurveGeomIso.inv,
    ← toAdd_ofAdd (W.multiplicativeLevelEquivExactOrder hζ α).val,
    ← toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
    toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder]
  simp only [Over.comp_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Over a separably closed field, `multiplicativeLevelEquivExactOrder` evaluates the embedding
of the group of roots of unity into the point group at `ζ`. -/
theorem coe_multiplicativeLevelEquivExactOrder [IsSepClosed F]
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    (W.multiplicativeLevelEquivExactOrder hζ α).val =
      (W.multiplicativeLevelPointsEquiv hζ.neZero'.out α).val (.ofMul hζ.toRootsOfUnity) := by
  rw [multiplicativeLevelPointsEquiv_apply, toMul_ofMul, Category.assoc,
    ← toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder,
    MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- The diamond operator of a unit `a` modulo `N` multiplies the value at `ζ` by `a`. -/
@[simp]
theorem coe_multiplicativeLevelEquivExactOrder_multiplicativeLevelDiamondHom_app (a : (ZMod N)ˣ)
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    (W.multiplicativeLevelEquivExactOrder hζ
      ((multiplicativeLevelDiamondHom a).app (op W.toEllObj) α)).val =
        (a : ZMod N).val • (W.multiplicativeLevelEquivExactOrder hζ α).val := by
  -- the immersion is a group homomorphism, so it commutes with powers (`MonObj.pow_comp`)
  have : IsMonHom (multiplicativeLevelEquiv W.toEllObj α).val :=
    (multiplicativeLevelEquiv W.toEllObj α).property.left
  apply Multiplicative.ofAdd.injective
  apply W.toEllipticCurveGeomPointsMulEquiv.symm.injective
  rw [ofAdd_nsmul, map_pow,
    toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder,
    toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder,
    multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app, Category.assoc,
    ← Category.assoc, GroupScheme.comp_muPow, MonObj.pow_comp]

/-- A change of variables carries the value at `ζ` of the pulled-back level structure to the value
at `ζ` of the original one. -/
@[simp]
theorem equivVariableChange_multiplicativeLevelEquivExactOrder_map (C : VariableChange F)
    (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    Affine.Point.equivVariableChange W C
      (((C • W).multiplicativeLevelEquivExactOrder hζ ((multiplicativeLevel (Spec (.of F)) N).map
        (W.toEllObjVariableChangeIso C).hom.op α)).val) =
      (W.multiplicativeLevelEquivExactOrder hζ α).val := by
  apply W.projModelPointsEquiv.symm.injective
  apply Subtype.ext
  rw [← projModelPointsEquiv_symm_projModelVariableChangeIso_hom,
    projModelPointsEquiv_symm_multiplicativeLevelEquivExactOrder,
    projModelPointsEquiv_symm_multiplicativeLevelEquivExactOrder,
    comp_multiplicativeLevelEquiv_map_comp_projModelVariableChangeIso_hom]

end PrimitiveRoot

end WeierstrassCurve
