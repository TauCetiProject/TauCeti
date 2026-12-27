/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Cobar.Scaling
public import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.AlgebraicTopology.CosimplicialObject.Homotopy
import TauCeti.AlgebraicTopology.SimplicialObject.Cylinder

/-!
# Scaling homotopy on the Weierstrass cobar complex

The cobar complex with coefficients in the Hodge power `ω^k` has two weights in play.
The twist `k` governs transport along arrows. The scaling weight grades polynomials on
strings of arrows, and is always nonnegative. We show that projection to scaling weight
`k` is homotopic to the identity. In particular the whole twisted complex is contractible
when `k < 0`.

Over the Laurent polynomial ring, mark a final segment of the vertices of a string by
a simplex of `Δ[1]`. Scale each marked curve by `T⁻¹` and transport the arrows accordingly.
A cochain takes values in the Hodge power at the last vertex, so if this vertex is marked
we must multiply by `T⁻ᵏ` to return to the original frame. Taking constant coefficients
now gives a cylinder homotopy on the opposite simplicial object. Its two ends are the
identity (no vertices marked) and the weight projection (all vertices marked).

We use the grading of the Weierstrass Hopf algebroid in T. Bauer, *Computation of the
homotopy of the spectrum tmf*, §3, with degrees halved. The passage from the cylinder to
cochains uses `SimplicialObject.Homotopy.ofCylinderHom` and
`SimplicialObject.Homotopy.toCochainHomotopy`.
-/

public noncomputable section

open CategoryTheory LaurentPolynomial Simplicial

namespace TauCeti.WeierstrassHopfAlgebroid

open _root_.WeierstrassCurve
open _root_.WeierstrassCurve.VariableChange (scaling)
open TauCeti.ActionGroupoid

variable {m n : SimplexCategory}

/-! ### Scaling a final segment of a string -/

private def vertexUnit (A : Type*) [CommRing A] (i : Fin 2) : (LaurentPolynomial A)ˣ :=
  (genericUnit A)⁻¹ ^ i.val

private theorem map_vertexUnit {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (i : Fin 2) :
    Units.map (AddMonoidAlgebra.mapRingHom ℤ φ :
      LaurentPolynomial A →* LaurentPolynomial B) (vertexUnit A i) = vertexUnit B i := by
  rw [vertexUnit, map_pow, map_inv, units_map_mapRingHom_genericUnit, vertexUnit]

variable {A : Type*} [CommRing A]

section

variable (α : n ⟶ ⦋1⦌) (F : ComposableArrows
  (ActionCategory (VariableChange (LaurentPolynomial A)) (WeierstrassCurve (LaurentPolynomial A)))
  n.len)

private def scaleString :
    ComposableArrows (ActionCategory (VariableChange (LaurentPolynomial A))
      (WeierstrassCurve (LaurentPolynomial A))) n.len :=
  F.copyObj (fun i ↦ ActionCategory.objEquiv _ _
    (scaling _ (vertexUnit A (α.toOrderHom i)) • (F.obj i).back))
    fun i ↦ asIso (Functor.Elements.homMk (scaling _ (vertexUnit A (α.toOrderHom i))) rfl)

private theorem scaleString_obj (i : Fin (n.len + 1)) :
    ((scaleString α F).obj i).back =
      scaling _ (vertexUnit A (α.toOrderHom i)) • (F.obj i).back := (rfl)

private theorem scaleString_map {i j : Fin (n.len + 1)} (f : i ⟶ j) :
    ((scaleString α F).map f).hom = scaling _ (vertexUnit A (α.toOrderHom j)) *
      (F.map f).hom * (scaling _ (vertexUnit A (α.toOrderHom i)))⁻¹ := by
  simp only [scaleString, Functor.copyObj, ActionCategory.comp_hom, asIso_hom, asIso_inv,
    ActionCategory.inv_hom]

end

private def scaleMap (α : n ⟶ ⦋1⦌) :
    cobarRing n.len →+* LaurentPolynomial (cobarRing n.len) :=
  (cobarNerveEquiv _ n.len).symm (scaleString α (cobarNerveEquiv _ n.len C))

private theorem scaleMap_zero (n : SimplexCategory) :
    scaleMap (SimplexCategory.const n ⦋1⦌ 0) = C := by
  apply (cobarNerveEquiv _ n.len).injective
  rw [scaleMap, Equiv.apply_symm_apply]
  apply ComposableArrows.ext_of_back_obj_zero_of_hom_map
  · simp [scaleString_obj, vertexUnit, -VariableChange.scaling_apply]
  · intro i
    simp [scaleString_map, vertexUnit, -VariableChange.scaling_apply]

private theorem scaleMap_one (n : SimplexCategory) :
    scaleMap (SimplexCategory.const n ⦋1⦌ 1) = cobarScaling n.len := by
  apply (cobarRingEquiv _ n.len).injective
  rw [cobarRingEquiv_cobarScaling, ← nerveEquiv_cobarNerveEquiv, scaleMap,
    Equiv.apply_symm_apply, ← nerveEquiv_cobarNerveEquiv]
  simp only [nerveEquiv_apply, scaleString_obj, scaleString_map, vertexUnit,
    SimplexCategory.const_apply, MulAut.conj_apply]
  simp

private theorem scaleMap_comp_cobarMap (f : m ⟶ n) (α : n ⟶ ⦋1⦌) :
    (scaleMap α).comp (cobarMap f) =
      (AddMonoidAlgebra.mapRingHom ℤ (cobarMap f)).comp (scaleMap (f ≫ α)) := by
  apply (cobarNerveEquiv _ m.len).injective
  rw [cobarNerveEquiv_comp_cobarMap, cobarNerveEquiv_comp, scaleMap, scaleMap,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := cobarNerveEquiv_comp (AddMonoidAlgebra.mapRingHom ℤ (cobarMap f)) m.len C
  rw [mapRingHom_comp_C, cobarNerveEquiv_comp_cobarMap] at h
  -- Scaling and restriction commute vertex by vertex, by definition of the nerve.
  refine Eq.trans (b := scaleString (f ≫ α) ((nerve _).map f.op
    (cobarNerveEquiv _ n.len C))) ?_ ?_
  · rfl
  rw [h]
  apply ComposableArrows.ext_of_back_obj_zero_of_hom_map
  · simp only [scaleString_obj, Functor.mapComposableArrows_obj_obj, ActionCategory.back_map_obj,
      mapMulActionHom_apply, ← map_variableChange, VariableChange.map_scaling, map_vertexUnit]
  · intro i
    simp only [scaleString_map, Functor.mapComposableArrows_obj_map, ActionCategory.map_map_hom,
      map_mul, map_inv, VariableChange.mapHom_apply, VariableChange.map_scaling, map_vertexUnit]

/-! ### Transport back to the original Hodge frame -/

private def lastFactor (k : ℤ) (α : n ⟶ ⦋1⦌) : LaurentPolynomial (cobarRing n.len) :=
  ↑(vertexUnit (cobarRing n.len) (α.toOrderHom (Fin.last n.len)) ^ k)

private theorem lastFactor_mul_scaleMap_cobarWeight (k : ℤ) (f : m ⟶ n) (α : n ⟶ ⦋1⦌) :
    lastFactor k α * scaleMap α (cobarWeight k f) =
      C (cobarWeight k f) *
        AddMonoidAlgebra.mapRingHom ℤ (cobarMap f) (lastFactor k (f ≫ α)) := by
  have h (i : Fin 2) :
      AddMonoidAlgebra.mapRingHom ℤ (cobarMap f)
        ↑(vertexUnit (cobarRing m.len) i ^ k) =
        (vertexUnit (cobarRing n.len) i ^ k : (LaurentPolynomial (cobarRing n.len))ˣ) := by
    apply congrArg Units.val (a₁ := Units.map (AddMonoidAlgebra.mapRingHom ℤ (cobarMap f) :
      LaurentPolynomial (cobarRing m.len) →* LaurentPolynomial (cobarRing n.len))
        (vertexUnit (cobarRing m.len) i ^ k))
    rw [map_zpow, map_vertexUnit]
  rw [map_cobarWeight, map_cobarWeight, scaleMap, Equiv.apply_symm_apply, scaleString_map,
    lastFactor, lastFactor, h]
  simp only [← VariableChange.scalingHom_apply, map_mul, map_inv]
  simp only [VariableChange.scalingHom_apply, VariableChange.scaling_apply, ← Units.val_mul,
    SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, mul_zpow,
    inv_zpow, zpow_neg, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

private def scaleComponent (k : ℤ) (α : n ⟶ ⦋1⦌) : cobarRing n.len →+ cobarRing n.len :=
  (LaurentPolynomial.lcoeff ℤ 0).toAddMonoidHom.comp
    ((AddMonoidHom.mulLeft (lastFactor k α)).comp (scaleMap α).toAddMonoidHom)

private theorem scaleComponent_apply (k : ℤ) (α : n ⟶ ⦋1⦌) (x : cobarRing n.len) :
    scaleComponent k α x = (lastFactor k α * scaleMap α x).coeff 0 := by
  simp [scaleComponent]

private theorem scaleComponent_naturality (k : ℤ) (f : m ⟶ n) (α : n ⟶ ⦋1⦌)
    (x : cobarRing m.len) :
    scaleComponent k α (weightedCobarMap k f x) =
      weightedCobarMap k f (scaleComponent k (f ≫ α) x) := by
  simp only [scaleComponent_apply, weightedCobarMap_apply, map_mul]
  rw [← mul_assoc, lastFactor_mul_scaleMap_cobarWeight, mul_assoc, coeff_C_mul]
  rw [← RingHom.comp_apply, scaleMap_comp_cobarMap,
    RingHom.comp_apply, ← map_mul, AddMonoidAlgebra.coeff_mapRingHom]

private theorem scaleComponent_zero (k : ℤ) (n : SimplexCategory) (x : cobarRing n.len) :
    scaleComponent k (SimplexCategory.const n ⦋1⦌ 0) x = x := by
  simp [scaleComponent_apply, lastFactor, vertexUnit, scaleMap_zero]

private theorem scaleComponent_one (k : ℤ) (n : SimplexCategory) (x : cobarRing n.len) :
    scaleComponent k (SimplexCategory.const n ⦋1⦌ 1) x = cobarScalingComponent n.len k x := by
  rw [scaleComponent_apply, scaleMap_one, mul_comm, cobarScalingComponent_apply]
  simp only [lastFactor, vertexUnit, SimplexCategory.const_apply, Fin.val_one, pow_one, inv_zpow]
  rw [← zpow_neg, genericUnit_zpow_val, coeff_mul_T, zero_sub, neg_neg]

/-! ### The cylinder homotopy -/

open SimplicialObject

private def scaleComponentOp (k : ℤ) {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋1⦌) :
    (weightedCobarObject k).op.obj n ⟶ (weightedCobarObject k).op.obj n :=
  (AddCommGrpCat.ofHom (scaleComponent k α)).op

private def scalingCylinder (k : ℤ) :
    (cylinder AddCommGrpCat.{0}ᵒᵖ).obj (weightedCobarObject k).op ⟶
      (weightedCobarObject k).op where
  app n := cylinderDesc (scaleComponentOp k)
  naturality m n f := by
    apply cylinder_hom_ext
    intro α
    rw [cylinderι_map_assoc, cylinderι_desc, ← Category.assoc, cylinderι_desc]
    apply Quiver.Hom.unop_inj
    ext x
    exact (scaleComponent_naturality k f.unop α x).symm

private def scalingHomotopy (k : ℤ) :
    SimplicialObject.Homotopy (NatTrans.op (𝟙 (weightedCobarObject k)))
      (NatTrans.op (weightedCobarObjectComponent k k)) := by
  refine SimplicialObject.Homotopy.ofCylinderHom (scalingCylinder k) ?_ ?_
  · ext n : 1
    simp only [NatTrans.comp_app, cylinderι₀_app_app, scalingCylinder, cylinderι_desc]
    apply Quiver.Hom.unop_inj
    ext x
    exact scaleComponent_zero k n.unop x
  · ext n : 1
    simp only [NatTrans.comp_app, cylinderι₁_app_app, scalingCylinder, cylinderι_desc]
    apply Quiver.Hom.unop_inj
    ext x
    exact (scaleComponent_one k n.unop x).trans
      (DFunLike.congr_fun (weightedCobarObjectComponent_app_hom k k n.unop).symm x)

/-- The identity on the cobar complex with coefficients in `ω^k` is homotopic
to projection onto the cochains of scaling weight `k`. -/
def weightedCobarScalingHomotopy (k : ℤ) :
    _root_.Homotopy (𝟙 (weightedCobarComplex k)) (weightedCobarComplexComponent k k) :=
  (_root_.Homotopy.ofEq
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).map_id
      (weightedCobarObject k)).symm).trans <|
    (scalingHomotopy k).toCochainHomotopy.trans (_root_.Homotopy.ofEq (by
      ext n : 1
      refine (AlgebraicTopology.alternatingCofaceMapComplex_map_f _ n).trans ?_
      ext x
      exact DFunLike.congr_fun ((weightedCobarObjectComponent_app_hom k k ⦋n⦌).trans
        (weightedCobarComplexComponent_f_hom k k n).symm) x))

/-- On cohomology the scaling projection of weight `w` acts as the identity if `w = k`
and as zero otherwise. -/
@[simp]
theorem homologyMap_weightedCobarComplexComponent (k w : ℤ) (n : ℕ) :
    HomologicalComplex.homologyMap (weightedCobarComplexComponent k w) n =
      if k = w then 𝟙 _ else 0 := by
  have h := (weightedCobarScalingHomotopy k).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_id] at h
  split
  · subst w
    exact h.symm
  · rename_i hkw
    have hz : weightedCobarComplexComponent k k ≫ weightedCobarComplexComponent k w = 0 := by
      ext i x
      rw [HomologicalComplex.comp_f, AddCommGrpCat.hom_comp, weightedCobarComplexComponent_f_hom,
        weightedCobarComplexComponent_f_hom, HomologicalComplex.zero_f_apply,
        AddCommGrpCat.zero_apply]
      exact (cobarScalingComponent_cobarScalingComponent i w k x).trans (ite_eq_right hkw)
    rw [← Category.id_comp (HomologicalComplex.homologyMap _ _), h,
      ← HomologicalComplex.homologyMap_comp, hz, HomologicalComplex.homologyMap_zero]

/-- For negative Hodge powers the Weierstrass cobar complex is contractible. -/
def weightedCobarContraction {k : ℤ} (hk : k < 0) :
    _root_.Homotopy (𝟙 (weightedCobarComplex k)) 0 :=
  (weightedCobarScalingHomotopy k).trans (_root_.Homotopy.ofEq (by
    ext n x
    rw [weightedCobarComplexComponent_f_hom, HomologicalComplex.zero_f_apply,
      AddCommGrpCat.zero_apply]
    exact cobarScalingComponent_eq_zero_of_neg n hk x))

/-- The Weierstrass cobar cohomology vanishes in all degrees for negative Hodge powers. -/
theorem acyclic_weightedCobarComplex {k : ℤ} (hk : k < 0) :
    (weightedCobarComplex k).Acyclic :=
  (weightedCobarContraction hk).acyclic

end TauCeti.WeierstrassHopfAlgebroid
