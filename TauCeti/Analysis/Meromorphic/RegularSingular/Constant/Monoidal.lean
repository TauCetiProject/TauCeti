/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Equivalence
import TauCeti.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.ProdFin

/-!
# Tensor compatibility of regular singular realization

The standard product basis identifies the realization of a Kronecker product with the tensor
product of the two realizations. We check naturality on Laurent coefficient matrices and the
coherence identities on standard basis vectors. This makes the realization functor braided
monoidal for the existing symmetric monoidal structures.

## Main results

* `toRegularSingular_μ_tmul_apply` computes the tensor comparison on pure tensors.
* `toRegularSingular_ε_one` computes the unit comparison on the generator.
* For `‖q‖ < 1`, both directions of `regularSingularEquivalence` are braided and its unit
  and counit are monoidal natural transformations.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*,
  [§2.1](https://www.numdam.org/item/10.1016/j.ansens.2002.10.001/).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Matrix MonoidalCategory
open TauCeti.FrobeniusModuleCat
open scoped Kronecker ModuleCat.Algebra TensorProduct

namespace TauCeti

open holomorphicStructureSheaf meromorphicGerms

namespace ConstantDifferenceSystem

section Monoidal

/-- Realizing a tensor product evaluates the Laurent matrices before taking their
Kronecker product in the flattened product basis. -/
@[simp↓] theorem matrixOfLaurentCoeffs_tensorHom {K : Type*} [NontriviallyNormedField K] {q : Kˣ}
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    matrixOfLaurentCoeffs (f ⊗ₘ g).val =
      (matrixOfLaurentCoeffs f.val ⊗ₖ matrixOfLaurentCoeffs g.val).reindex
        finProdFinEquiv finProdFinEquiv := by
  rw [tensorHom_val, Finsupp.laurentFlatten_eq_mapRange,
    matrixOfLaurentCoeffs_mapRange_reindex, matrixOfLaurentCoeffs_laurentKronecker]

private noncomputable def stdBasis (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size) (meromorphicGerms ℂ 0) ((toRegularSingular q).obj A).obj.carrier :=
  Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size)

private noncomputable def unitBasis (q : ℂˣ) :
    Module.Basis Unit (meromorphicGerms ℂ 0)
      (𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier :=
  Module.Basis.singleton Unit (meromorphicGerms ℂ 0)

private noncomputable def tensorBasis {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size × Fin B.size) (meromorphicGerms ℂ 0)
      ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier :=
  (stdBasis q A).tensorProduct (stdBasis q B)

private noncomputable def tripleTensorBasis {q : ℂˣ} (A B C : ConstantDifferenceSystem q) :
    Module.Basis ((Fin A.size × Fin B.size) × Fin C.size) (meromorphicGerms ℂ 0)
      (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B) ⊗
        (toRegularSingular q).obj C).obj.carrier :=
  (tensorBasis A B).tensorProduct (stdBasis q C)

private noncomputable def leftUnitTensorBasis {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Module.Basis (Unit × Fin A.size) (meromorphicGerms ℂ 0)
      (𝟙_ (isRegularSingular q).FullSubcategory ⊗ (toRegularSingular q).obj A).obj.carrier :=
  (unitBasis q).tensorProduct (stdBasis q A)

private noncomputable def rightUnitTensorBasis {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size × Unit) (meromorphicGerms ℂ 0)
      ((toRegularSingular q).obj A ⊗ 𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier :=
  (stdBasis q A).tensorProduct (unitBasis q)

private noncomputable def tmulC {X Y : (isRegularSingular q).FullSubcategory}
    (x : X.obj.carrier) (y : Y.obj.carrier) : (X ⊗ Y).obj.carrier :=
  x ⊗ₜ[meromorphicGerms ℂ 0] y

/-- The identity in the full subcategory acts as the identity on the carrier. -/
private theorem id_hom_apply {X : (isRegularSingular q).FullSubcategory} (x : X.obj.carrier) :
    (𝟙 X : X ⟶ X).hom.hom.f.hom x = x := by
  rw [ObjectProperty.FullSubcategory.id_hom, FrobeniusModuleCat.id_hom_f, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- A composite in the full subcategory acts by composing the underlying linear maps. -/
private theorem comp_hom_apply {X Y Z : (isRegularSingular q).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj.carrier) :
    (f ≫ g).hom.hom.f.hom x = g.hom.hom.f.hom (f.hom.hom.f.hom x) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The basis vector of the tensor unit is `1 : ℂ({z})`. -/
private theorem unitBasis_apply (q : ℂˣ) : unitBasis q () = (1 : meromorphicGerms ℂ 0) := by
  -- The carrier of the tensor unit of `(isRegularSingular q).FullSubcategory` is `ℂ({z})`.
  change Module.Basis.singleton Unit (meromorphicGerms ℂ 0) () = 1
  simp

private def assocEquiv {q : ℂˣ} (A B C : ConstantDifferenceSystem q) :
    Fin ((A ⊗ B) ⊗ C).size ≃ Fin (A ⊗ (B ⊗ C)).size :=
  finCongr (Nat.mul_assoc A.size B.size C.size)

private def leftUnitEquiv {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Fin (𝟙_ (ConstantDifferenceSystem q) ⊗ A).size ≃ Fin A.size :=
  finCongr (Nat.one_mul A.size)

private def rightUnitEquiv {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Fin (A ⊗ 𝟙_ (ConstantDifferenceSystem q)).size ≃ Fin A.size :=
  finCongr (Nat.mul_one A.size)

private def tensorProdEquiv {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    Fin A.size × Fin B.size ≃ Fin (A ⊗ B).size :=
  finProdFinEquiv

private theorem tensorBasis_apply {q : ℂˣ} (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    tensorBasis A B (a, b) = tmulC (stdBasis q A a) (stdBasis q B b) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem tripleTensorBasis_apply {q : ℂˣ} (A B C : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) (c : Fin C.size) :
    tripleTensorBasis A B C ((a, b), c) =
      tmulC (tmulC (stdBasis q A a) (stdBasis q B b)) (stdBasis q C c) :=
  (Basis.tensorProduct_apply (tensorBasis A B) (stdBasis q C) (a, b) c).trans
    (congrArg (fun u ↦ tmulC u (stdBasis q C c)) (tensorBasis_apply A B a b))

private theorem leftUnitTensorBasis_apply {q : ℂˣ} (A : ConstantDifferenceSystem q)
    (a : Fin A.size) :
    leftUnitTensorBasis A ((), a) = tmulC (unitBasis q ()) (stdBasis q A a) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem rightUnitTensorBasis_apply {q : ℂˣ} (A : ConstantDifferenceSystem q)
    (a : Fin A.size) :
    rightUnitTensorBasis A (a, ()) = tmulC (stdBasis q A a) (unitBasis q ()) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem whiskerRight_tmulC {X X' Y : (isRegularSingular q).FullSubcategory}
    (f : X ⟶ X') (x : X.obj.carrier) (y : Y.obj.carrier) :
    (f ▷ Y).hom.hom.f.hom (tmulC x y) = tmulC (f.hom.hom.f.hom x) y := by
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change ((f.hom ▷ Y.obj).hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y)) = _
  rw [FrobeniusModuleCat.whiskerRight_hom_f]
  exact ModuleCat.MonoidalCategory.whiskerRight_apply f.hom.hom.f Y.obj.carrier x y

private theorem whiskerLeft_tmulC (X : (isRegularSingular q).FullSubcategory)
    {Y Y' : (isRegularSingular q).FullSubcategory} (g : Y ⟶ Y')
    (x : X.obj.carrier) (y : Y.obj.carrier) :
    (X ◁ g).hom.hom.f.hom (tmulC x y) = tmulC x (g.hom.hom.f.hom y) := by
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change ((X.obj ◁ g.hom).hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y)) = _
  rw [FrobeniusModuleCat.whiskerLeft_hom_f]
  exact ModuleCat.MonoidalCategory.whiskerLeft_apply X.obj.carrier g.hom.hom.f x y

private theorem associator_tmulC (X Y Z : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) (y : Y.obj.carrier) (z : Z.obj.carrier) :
    (α_ X Y Z).hom.hom.hom.f.hom (tmulC (tmulC x y) z) = tmulC x (tmulC y z) := by
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change (α_ X.obj Y.obj Z.obj).hom.hom.f.hom
    ((x ⊗ₜ[meromorphicGerms ℂ 0] y) ⊗ₜ[meromorphicGerms ℂ 0] z) = _
  rw [FrobeniusModuleCat.associator_hom_hom_f]
  exact ModuleCat.MonoidalCategory.associator_hom_apply x y z

private theorem leftUnitor_tmulC (X : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) :
    (λ_ X).hom.hom.hom.f.hom (tmulC (unitBasis q ()) x) = x := by
  let u : meromorphicGerms ℂ 0 := 1
  have hu : unitBasis q () = u := unitBasis_apply q
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change (λ_ X.obj).hom.hom.f.hom (unitBasis q () ⊗ₜ[meromorphicGerms ℂ 0] x) = _
  rw [FrobeniusModuleCat.leftUnitor_hom_hom_f, hu]
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply u x).trans
    (one_smul (meromorphicGerms ℂ 0) x)

private theorem rightUnitor_tmulC (X : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) :
    (ρ_ X).hom.hom.hom.f.hom (tmulC x (unitBasis q ())) = x := by
  let u : meromorphicGerms ℂ 0 := 1
  have hu : unitBasis q () = u := unitBasis_apply q
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change (ρ_ X.obj).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] unitBasis q ()) = _
  rw [FrobeniusModuleCat.rightUnitor_hom_hom_f, hu]
  exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply x u).trans
    (one_smul (meromorphicGerms ℂ 0) x)

private theorem braiding_tmulC (X Y : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) (y : Y.obj.carrier) :
    (β_ X Y).hom.hom.hom.f.hom (tmulC x y) = tmulC y x := by
  -- The monoidal structure maps of the full subcategory and `tmulC` are by definition those of
  -- `FrobeniusModuleCat` on pure tensors; `change` states the goal there.
  change (β_ X.obj Y.obj).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y) = _
  rw [FrobeniusModuleCat.braiding_hom_hom_f]
  exact ModuleCat.MonoidalCategory.braiding_hom_apply x y

private theorem stdBasis_systemMatrix (q : ℂˣ) (X : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj X).obj.systemMatrix (stdBasis q X) =
      (MatrixDifferenceSystem.ofConstant q X.matrix).matrix := by
  dsimp only [stdBasis, toRegularSingular_obj_obj]
  exact MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _

/-- The system matrix of the tensor unit in its basis `1` is the realized system matrix of the
unit `⟨1, 1⟩`, namely the identity. -/
private theorem systemMatrix_unitBasis (q : ℂˣ) :
    (𝟙_ (isRegularSingular q).FullSubcategory).obj.systemMatrix (unitBasis q) = 1 :=
  -- The tensor unit of the full subcategory is that of `FrobeniusModuleCat`, with basis `1`.
  systemMatrix_tensorUnit

private def tensorUnitIso (q : ℂˣ) :
    𝟙_ (isRegularSingular q).FullSubcategory ≅
      (toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q)) :=
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMk
    ((unitBasis q).equiv (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
      finOneEquiv.symm).toModuleIso
    ((map_comp_linearization_hom_iff_toMatrix (unitBasis q)
      (stdBasis q (𝟙_ (ConstantDifferenceSystem q))) _).mpr (by
        rw [systemMatrix_unitBasis, stdBasis_systemMatrix]
        simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
          Module.Basis.toMatrix_basis_equiv_eq_toMatrix_toPEquiv_symm, PEquiv.map_toMatrix]
        simp only [Equiv.symm_symm, Units.val_one, Matrix.mul_one, RingEquiv.toRingHom_eq_coe,
          AlgEquiv.toRingEquiv_toRingHom, MatrixDifferenceSystem.ofConstant_matrix,
          tensorUnit_matrix, GeneralLinearGroup.map_one, Matrix.one_mul])))

/-- In the tensor product of the standard bases, the system matrix of a tensor product of
realized constant systems is the Kronecker product of the realized system matrices. -/
private theorem systemMatrix_tensorBasis (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    ((((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.systemMatrix
        (tensorBasis A B)) : Matrix _ _ (meromorphicGerms ℂ 0)) =
      (A.matrix.val ⊗ₖ B.matrix.val).map (algebraMap ℂ (meromorphicGerms ℂ 0)) := by
  -- The tensor product of the full subcategory is that of `FrobeniusModuleCat`, and
  -- `tensorBasis A B` is the tensor product of the standard bases.
  refine (coe_systemMatrix_tensorObj (stdBasis q A) (stdBasis q B)).trans ?_
  simp only [stdBasis_systemMatrix, MatrixDifferenceSystem.ofConstant_matrix,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_kronecker]

/-- In its standard basis, the realized system matrix of `A ⊗ B` is the Kronecker product of the
realized system matrices, reindexed along `tensorProdEquiv A B`. -/
private theorem stdBasis_systemMatrix_tensorObj (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    ((((toRegularSingular q).obj (A ⊗ B)).obj.systemMatrix (stdBasis q (A ⊗ B))) :
        Matrix _ _ (meromorphicGerms ℂ 0)) =
      ((A.matrix.val ⊗ₖ B.matrix.val).map (algebraMap ℂ (meromorphicGerms ℂ 0))).submatrix
        (tensorProdEquiv A B).symm (tensorProdEquiv A B).symm := by
  rw [stdBasis_systemMatrix, MatrixDifferenceSystem.ofConstant_matrix,
    Matrix.GeneralLinearGroup.val_map_apply, tensorObj_matrix_val, Matrix.reindex_apply,
    Matrix.submatrix_map, tensorProdEquiv]

private def tensorObjIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B ≅
      (toRegularSingular q).obj (A ⊗ B) :=
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMk
    ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)).toModuleIso
    ((map_comp_linearization_hom_iff_toMatrix (tensorBasis A B) (stdBasis q (A ⊗ B)) _).mpr (by
      rw [systemMatrix_tensorBasis, stdBasis_systemMatrix_tensorObj]
      simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
        Module.Basis.toMatrix_basis_equiv_eq_toMatrix_toPEquiv_symm, PEquiv.map_toMatrix]
      exact PEquiv.toMatrix_toPEquiv_mul_eq_reindex_mul (tensorProdEquiv A B) _)))

private theorem tensorObjIso_hom_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (m : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier) :
    (tensorObjIso q A B).hom.hom.hom.f.hom m =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)) m := by
  have hf : (tensorObjIso q A B).hom.hom.hom.f =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)).toModuleIso.hom :=
    FrobeniusModuleCat.isoMk_hom_hom_f _ _
  rw [hf, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]

private theorem tensorUnitIso_hom_basis (q : ℂˣ) :
    (tensorUnitIso q).hom.hom.hom.f.hom (unitBasis q ()) =
      stdBasis q (𝟙_ (ConstantDifferenceSystem q)) 0 := by
  have hf : (tensorUnitIso q).hom.hom.hom.f = ((unitBasis q).equiv
      (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
      (finOneEquiv.symm : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)).toModuleIso.hom :=
    FrobeniusModuleCat.isoMk_hom_hom_f _ _
  rw [hf, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    Basis.equiv_apply]
  -- `finOneEquiv.symm ()` is the unique index `0` of `Fin 1`.
  rfl

private theorem tensorBasis_equiv {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    (tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B) =
      piTensorEquiv (meromorphicGerms ℂ 0) A.size B.size := by
  unfold tensorBasis stdBasis tensorProdEquiv
  exact tensorProduct_basisFun_equiv A.size B.size

private theorem tensorObjIso_hom_tmul_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (v : ((toRegularSingular q).obj A).obj.carrier)
    (w : ((toRegularSingular q).obj B).obj.carrier)
    (i : Fin A.size) (j : Fin B.size) :
    let v' : Fin A.size → meromorphicGerms ℂ 0 := v
    let w' : Fin B.size → meromorphicGerms ℂ 0 := w
    let res : Fin (A ⊗ B).size → meromorphicGerms ℂ 0 :=
      (tensorObjIso q A B).hom.hom.hom.f.hom (tmulC v w)
    res (tensorProdEquiv A B (i, j)) = v' i * w' j := by
  intro v' w' res
  unfold res
  rw [tensorObjIso_hom_apply, tensorBasis_equiv]
  exact piTensorEquiv_tmul_apply v' w' i j

private theorem tensorObjIso_hom_tmul_basis (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    (tensorObjIso q A B).hom.hom.hom.f.hom (tmulC (stdBasis q A a) (stdBasis q B b)) =
      stdBasis q (A ⊗ B) (tensorProdEquiv A B (a, b)) := by
  rw [← tensorBasis_apply A B a b, tensorObjIso_hom_apply, Basis.equiv_apply]

private theorem toRegularSingular_map_stdBasis (q : ℂˣ)
    {X Y : ConstantDifferenceSystem q} (u : X ⟶ Y) (s : Fin X.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom (stdBasis q X s) :
      Fin Y.size → meromorphicGerms ℂ 0) =
      matrixOfLaurentCoeffs u.val *ᵥ Pi.basisFun (meromorphicGerms ℂ 0) (Fin X.size) s := by
  rw [toRegularSingular_map_hom_hom_f_hom]
  unfold stdBasis
  exact Matrix.mulVecLin_apply _ _

private theorem toRegularSingular_map_stdBasis_entry (q : ℂˣ)
    {X Y : ConstantDifferenceSystem q} (u : X ⟶ Y) (s : Fin X.size) (t : Fin Y.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom (stdBasis q X s) :
      Fin Y.size → meromorphicGerms ℂ 0) t = matrixOfLaurentCoeffs u.val t s := by
  rw [toRegularSingular_map_stdBasis]
  simp [Pi.basisFun_apply, Matrix.mulVec_single]

private theorem reindex_hom_basis (q : ℂˣ) {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (f : A ⟶ B) (h : f.val = Equiv.laurentReindexMatrix e)
    (a : Fin A.size) :
    ((toRegularSingular q).map f).hom.hom.f.hom (stdBasis q A a) =
      stdBasis q B (e a) := by
  have he : matrixOfLaurentCoeffs f.val *ᵥ Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) a =
      Pi.basisFun (meromorphicGerms ℂ 0) (Fin B.size) (e a) := by
    rw [h, Equiv.laurentReindexMatrix_eq_single, matrixOfLaurentCoeffs_single,
      zpow_zero, one_smul, PEquiv.map_toMatrix, Pi.basisFun_apply, Pi.basisFun_apply,
      Matrix.mulVec_single_one]
    exact PEquiv.transpose_toMatrix_toPEquiv_apply e.symm a
  unfold stdBasis
  exact (toRegularSingular_map_stdBasis q f a).trans he

private theorem tensorHom_toRegularSingular_compat (q : ℂˣ)
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (tensorObjIso q A₁ A₂).hom ≫ (toRegularSingular q).map (f ⊗ₘ g) =
      ((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫
        (tensorObjIso q B₁ B₂).hom := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tensorBasis A₁ A₂).ext fun ⟨a, b⟩ ↦ ?_
  have hB : tensorBasis A₁ A₂ (a, b) = tmulC (stdBasis q A₁ a) (stdBasis q A₂ b) :=
    tensorBasis_apply A₁ A₂ a b
  have hL : ((tensorObjIso q A₁ A₂).hom ≫ (toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
      (tensorBasis A₁ A₂ (a, b)) =
      ((toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
        (stdBasis q (A₁ ⊗ A₂) (tensorProdEquiv A₁ A₂ (a, b))) := by
    rw [comp_hom_apply]
    rw [hB, tensorObjIso_hom_tmul_basis]
  have hR : (((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫
        (tensorObjIso q B₁ B₂).hom).hom.hom.f.hom (tensorBasis A₁ A₂ (a, b)) =
      (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
        (tmulC (((toRegularSingular q).map f).hom.hom.f.hom (stdBasis q A₁ a))
          (((toRegularSingular q).map g).hom.hom.f.hom (stdBasis q A₂ b))) := by
    rw [comp_hom_apply]
    -- The tensor product of morphisms of the full subcategory is that of `FrobeniusModuleCat`.
    change (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
      ((((toRegularSingular q).map f).hom ⊗ₘ ((toRegularSingular q).map g).hom).hom.f.hom
        (tensorBasis A₁ A₂ (a, b))) = _
    rw [hB, FrobeniusModuleCat.tensorHom_hom_f]
    exact congrArg (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
      (ModuleCat.MonoidalCategory.tensorHom_tmul
        ((toRegularSingular q).map f).hom.hom.f ((toRegularSingular q).map g).hom.hom.f
        (stdBasis q A₁ a) (stdBasis q A₂ b))
  rw [hL, hR]
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := (tensorProdEquiv B₁ B₂).surjective p
  have hrv := tensorObjIso_hom_tmul_apply q B₁ B₂
    (((toRegularSingular q).map f).hom.hom.f.hom (stdBasis q A₁ a))
    (((toRegularSingular q).map g).hom.hom.f.hom (stdBasis q A₂ b)) i j
  -- Realized vectors are functions `Fin _ → ℂ({z})`, evaluated at a flattened index.
  change (((toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
      (stdBasis q (A₁ ⊗ A₂) (tensorProdEquiv A₁ A₂ (a, b))) :
      Fin (B₁ ⊗ B₂).size → meromorphicGerms ℂ 0) (tensorProdEquiv B₁ B₂ (i, j)) = _
  rw [hrv, toRegularSingular_map_stdBasis_entry, toRegularSingular_map_stdBasis_entry,
    toRegularSingular_map_stdBasis_entry]
  rw [matrixOfLaurentCoeffs_tensorHom]
  simp [tensorProdEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

private theorem associator_hom_basis (q : ℂˣ) (A B C : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) (c : Fin C.size) :
    ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (stdBasis q ((A ⊗ B) ⊗ C) (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))) =
      stdBasis q (A ⊗ (B ⊗ C)) (tensorProdEquiv A (B ⊗ C) (a, tensorProdEquiv B C (b, c))) :=
  (reindex_hom_basis q (A := (A ⊗ B) ⊗ C) (B := A ⊗ (B ⊗ C)) (assocEquiv A B C)
    (α_ A B C).hom (associator_hom_val A B C)
    (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))).trans
    (congrArg (stdBasis q (A ⊗ (B ⊗ C)))
      ((assocEquiv A B C).eq_symm_apply.mp
        (Fin.cast_mul_assoc_symm_finProdFinEquiv a b c).symm))

private theorem leftUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (stdBasis q (𝟙_ (ConstantDifferenceSystem q) ⊗ A)
          (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))) =
      stdBasis q A a :=
  (reindex_hom_basis q (A := 𝟙_ (ConstantDifferenceSystem q) ⊗ A) (B := A) (leftUnitEquiv A)
    (λ_ A).hom (leftUnitor_hom_val A)
    (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))).trans
    (congrArg (stdBasis q A) ((leftUnitEquiv A).eq_symm_apply.mp (Fin.cast_one_mul_symm a).symm))

private theorem rightUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ 𝟙_ (ConstantDifferenceSystem q))
          (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))) =
      stdBasis q A a :=
  (reindex_hom_basis q (A := A ⊗ 𝟙_ (ConstantDifferenceSystem q)) (B := A) (rightUnitEquiv A)
    (ρ_ A).hom (rightUnitor_hom_val A)
    (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))).trans
    (congrArg (stdBasis q A) ((rightUnitEquiv A).eq_symm_apply.mp (Fin.cast_mul_one_symm a).symm))

private theorem associator_toRegularSingular_compat (q : ℂˣ)
    (A B C : ConstantDifferenceSystem q) :
    (tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C ≫
      (tensorObjIso q (A ⊗ B) C).hom ≫ (toRegularSingular q).map (α_ A B C).hom =
      (α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
        ((toRegularSingular q).obj C)).hom ≫
        (toRegularSingular q).obj A ◁ (tensorObjIso q B C).hom ≫
          (tensorObjIso q A (B ⊗ C)).hom := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tripleTensorBasis A B C).ext fun ⟨⟨a, b⟩, c⟩ ↦ ?_
  have hL :
      (((tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C) ≫
        (tensorObjIso q (A ⊗ B) C).hom ≫
        (toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (tripleTensorBasis A B C ((a, b), c)) =
      ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (stdBasis q ((A ⊗ B) ⊗ C)
          (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))) := by
    rw [comp_hom_apply, comp_hom_apply]
    rw [tripleTensorBasis_apply, whiskerRight_tmulC, tensorObjIso_hom_tmul_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      ((α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
            ((toRegularSingular q).obj C)).hom ≫
          ((toRegularSingular q).obj A ◁ (tensorObjIso q B C).hom) ≫
          (tensorObjIso q A (B ⊗ C)).hom).hom.hom.f.hom
        (tripleTensorBasis A B C ((a, b), c)) =
      stdBasis q (A ⊗ (B ⊗ C))
        (tensorProdEquiv A (B ⊗ C) (a, tensorProdEquiv B C (b, c))) := by
    rw [comp_hom_apply, comp_hom_apply]
    rw [tripleTensorBasis_apply, associator_tmulC, whiskerLeft_tmulC,
      tensorObjIso_hom_tmul_basis, tensorObjIso_hom_tmul_basis]
  rw [hL, hR, associator_hom_basis]

private theorem leftUnitor_toRegularSingular_compat (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (λ_ ((toRegularSingular q).obj A)).hom =
      (tensorUnitIso q).hom ▷ (toRegularSingular q).obj A ≫
        (tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).hom ≫
          (toRegularSingular q).map (λ_ A).hom := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (leftUnitTensorBasis A).ext fun ⟨⟨⟩, a⟩ ↦ ?_
  have hL :
      (((tensorUnitIso q).hom ▷ (toRegularSingular q).obj A) ≫
        (tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).hom ≫
        (toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (leftUnitTensorBasis A ((), a)) =
      ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (stdBasis q (𝟙_ (ConstantDifferenceSystem q) ⊗ A)
          (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))) := by
    rw [comp_hom_apply, comp_hom_apply]
    rw [leftUnitTensorBasis_apply, whiskerRight_tmulC, tensorUnitIso_hom_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      (λ_ ((toRegularSingular q).obj A)).hom.hom.hom.f.hom (leftUnitTensorBasis A ((), a)) =
        stdBasis q A a := by
    rw [leftUnitTensorBasis_apply, leftUnitor_tmulC]
  rw [hL, hR, leftUnitor_hom_basis]

private theorem rightUnitor_toRegularSingular_compat (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (ρ_ ((toRegularSingular q).obj A)).hom =
      (toRegularSingular q).obj A ◁ (tensorUnitIso q).hom ≫
        (tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).hom ≫
          (toRegularSingular q).map (ρ_ A).hom := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (rightUnitTensorBasis A).ext fun ⟨a, ⟨⟩⟩ ↦ ?_
  have hL :
      (((toRegularSingular q).obj A ◁ (tensorUnitIso q).hom) ≫
        (tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).hom ≫
        (toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (rightUnitTensorBasis A (a, ())) =
      ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ 𝟙_ (ConstantDifferenceSystem q))
          (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))) := by
    rw [comp_hom_apply, comp_hom_apply]
    rw [rightUnitTensorBasis_apply, whiskerLeft_tmulC, tensorUnitIso_hom_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      (ρ_ ((toRegularSingular q).obj A)).hom.hom.hom.f.hom (rightUnitTensorBasis A (a, ())) =
        stdBasis q A a := by
    rw [rightUnitTensorBasis_apply, rightUnitor_tmulC]
  rw [hL, hR, rightUnitor_hom_basis]

@[no_expose] instance (q : ℂˣ) : (toRegularSingular q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    μIso := tensorObjIso q
    εIso := tensorUnitIso q
    μIso_hom_natural_left := fun f Y ↦ by
      have h := tensorHom_toRegularSingular_compat q f (𝟙 Y)
      simp only [CategoryTheory.Functor.map_id, tensorHom_id] at h
      exact h.symm
    μIso_hom_natural_right := fun X g ↦ by
      have h := tensorHom_toRegularSingular_compat q (𝟙 X) g
      simp only [CategoryTheory.Functor.map_id, id_tensorHom] at h
      exact h.symm
    associativity := associator_toRegularSingular_compat q
    left_unitality := leftUnitor_toRegularSingular_compat q
    right_unitality := rightUnitor_toRegularSingular_compat q }

/-- The tensorator of `toRegularSingular q` is the product-basis comparison `tensorObjIso`. -/
private theorem μ_toRegularSingular (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    Functor.LaxMonoidal.μ (toRegularSingular q) A B = (tensorObjIso q A B).hom := (rfl)

-- Simplify these coordinates before simp normalizes the scalar action in the carrier type.
/-- The tensorator of `toRegularSingular q` sends a pure tensor `v ⊗ₜ w` to the vector whose
coordinate at the flattened index `finProdFinEquiv (i, j)` is `v i * w j`. -/
@[simp↓] theorem toRegularSingular_μ_tmul_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (v : ((toRegularSingular q).obj A).obj.carrier)
    (w : ((toRegularSingular q).obj B).obj.carrier) (i : Fin A.size) (j : Fin B.size) :
    ((Functor.LaxMonoidal.μ (toRegularSingular q) A B).hom.hom.f.hom
        (v ⊗ₜ[meromorphicGerms ℂ 0] w) : Fin (A.size * B.size) → meromorphicGerms ℂ 0)
        (finProdFinEquiv (i, j)) =
      (v : Fin A.size → meromorphicGerms ℂ 0) i * (w : Fin B.size → meromorphicGerms ℂ 0) j :=
  tensorObjIso_hom_tmul_apply q A B v w i j

/-- The unit comparison of `toRegularSingular q` sends the generator `1` of the tensor unit to the
standard basis vector of `Fin 1 → ℂ({z})`. -/
@[simp↓] theorem toRegularSingular_ε_one (q : ℂˣ) :
    ((Functor.LaxMonoidal.ε (toRegularSingular q)).hom.hom.f.hom (1 : meromorphicGerms ℂ 0) :
      Fin 1 → meromorphicGerms ℂ 0) =
      (Pi.single 0 1 : Fin 1 → meromorphicGerms ℂ 0) := by
  have h := tensorUnitIso_hom_basis q
  rw [unitBasis_apply] at h
  exact h.trans (Pi.basisFun_apply _ _ _)

/-- The unit comparison sends a scalar to the corresponding one-coordinate vector. -/
theorem toRegularSingular_ε_apply (q : ℂˣ) (x : meromorphicGerms ℂ 0) :
    (Functor.LaxMonoidal.ε (toRegularSingular q)).hom.hom.f.hom x =
      (Pi.single 0 x : Fin 1 → meromorphicGerms ℂ 0) := by
  let ε : meromorphicGerms ℂ 0 →ₗ[meromorphicGerms ℂ 0] (Fin 1 → meromorphicGerms ℂ 0) :=
    (Functor.LaxMonoidal.ε (toRegularSingular q)).hom.hom.f.hom
  have h : ε (x * 1) = x • ε 1 := map_smul ε x 1
  have hone : ε 1 = Pi.single 0 1 := toRegularSingular_ε_one q
  rw [mul_one, hone, ← Pi.single_smul, smul_eq_mul, mul_one] at h
  exact h

@[simp↓] theorem toRegularSingular_ε_apply_apply (q : ℂˣ) (x : meromorphicGerms ℂ 0)
    (i : Fin 1) :
    ((Functor.LaxMonoidal.ε (toRegularSingular q)).hom.hom.f.hom x :
      Fin 1 → meromorphicGerms ℂ 0) i = x := by
  rw [toRegularSingular_ε_apply, Subsingleton.elim i 0, Pi.single_eq_same]

/-- The inverse unit comparison extracts the unique coordinate. -/
@[simp↓] theorem toRegularSingular_η_apply (q : ℂˣ) (v : Fin 1 → meromorphicGerms ℂ 0) :
    ((Functor.OplaxMonoidal.η (toRegularSingular q)).hom.hom.f.hom v : meromorphicGerms ℂ 0) =
      v 0 := by
  let ε := Functor.LaxMonoidal.ε (toRegularSingular q)
  let η := Functor.OplaxMonoidal.η (toRegularSingular q)
  -- The unit carriers identify `x` with a scalar and `y` with its one-coordinate vector.
  let x : (𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier := v 0
  let y : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.carrier := v
  have hv : Pi.single (0 : Fin 1) (v 0) = v := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ meromorphicGerms ℂ 0) 0 (v 0)
  have hε : ε.hom.hom.f.hom x = y := (toRegularSingular_ε_apply q (v 0)).trans hv
  have hid := (congrArg (fun f ↦ f.hom.hom.f.hom x)
    (Functor.Monoidal.ε_η (toRegularSingular q))).trans (id_hom_apply x)
  exact (congrArg (fun w ↦ η.hom.hom.f.hom w) hε.symm).trans
    ((comp_hom_apply ε η x).symm.trans hid)

/-- The inverse tensorator sends a coordinate vector to the scaled product basis vector. -/
@[simp↓] theorem toRegularSingular_δ_single (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (i : Fin A.size) (j : Fin B.size) (r : meromorphicGerms ℂ 0) :
    ((Functor.OplaxMonoidal.δ (toRegularSingular q) A B).hom.hom.f.hom
        (Pi.single (finProdFinEquiv (i, j)) r) :
        (Fin A.size → meromorphicGerms ℂ 0) ⊗[meromorphicGerms ℂ 0]
          (Fin B.size → meromorphicGerms ℂ 0)) =
      r • ((Pi.single i 1 : Fin A.size → meromorphicGerms ℂ 0) ⊗ₜ[meromorphicGerms ℂ 0]
        (Pi.single j 1 : Fin B.size → meromorphicGerms ℂ 0)) := by
  let E := piTensorEquiv (meromorphicGerms ℂ 0) A.size B.size
  let v : Fin (A.size * B.size) → meromorphicGerms ℂ 0 := Pi.single (finProdFinEquiv (i, j)) r
  let μ := Functor.LaxMonoidal.μ (toRegularSingular q) A B
  let δ := Functor.OplaxMonoidal.δ (toRegularSingular q) A B
  -- Use the realized carriers for the arguments of the tensorator and its inverse.
  let x : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier := E.symm v
  let y : ((toRegularSingular q).obj (A ⊗ B)).obj.carrier := v
  have hμ : μ.hom.hom.f.hom x = y :=
    (congrArg (fun f ↦ f.hom.hom.f.hom x) (μ_toRegularSingular q A B)).trans
      ((tensorObjIso_hom_apply q A B x).trans
        ((DFunLike.congr_fun (tensorBasis_equiv A B) x).trans (E.apply_symm_apply v)))
  have hid := (congrArg (fun f ↦ f.hom.hom.f.hom x)
    (Functor.Monoidal.μ_δ (toRegularSingular q) A B)).trans (id_hom_apply x)
  refine (congrArg (fun w ↦ δ.hom.hom.f.hom w) hμ.symm).trans
    ((comp_hom_apply μ δ x).symm.trans (hid.trans ?_))
  change E.symm v = _
  unfold E v
  rw [piTensorEquiv_symm_single, TensorProduct.smul_tmul', ← Pi.single_smul, smul_eq_mul,
    mul_one]

/-- Realization carries the braiding of constant systems to the braiding of regular
singular modules, through the tensor comparison maps of `toRegularSingular q`. -/
private theorem braiding_toRegularSingular_compat (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    Functor.LaxMonoidal.μ (toRegularSingular q) A B ≫
      (toRegularSingular q).map (β_ A B).hom =
      (β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom ≫
        Functor.LaxMonoidal.μ (toRegularSingular q) B A := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tensorBasis A B).ext fun ⟨a, b⟩ ↦ ?_
  rw [μ_toRegularSingular, μ_toRegularSingular]
  have hB : tensorBasis A B (a, b) = tmulC (stdBasis q A a) (stdBasis q B b) :=
    tensorBasis_apply A B a b
  have hL :
      ((tensorObjIso q A B).hom ≫ (toRegularSingular q).map (β_ A B).hom).hom.hom.f.hom
        (tensorBasis A B (a, b)) =
      ((toRegularSingular q).map (β_ A B).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ B) (tensorProdEquiv A B (a, b))) := by
    rw [comp_hom_apply]
    rw [hB, tensorObjIso_hom_tmul_basis]
  have hR :
      ((β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom ≫
        (tensorObjIso q B A).hom).hom.hom.f.hom (tensorBasis A B (a, b)) =
      stdBasis q (B ⊗ A) (tensorProdEquiv B A (b, a)) := by
    rw [comp_hom_apply]
    rw [hB, braiding_tmulC]
    exact tensorObjIso_hom_tmul_basis q B A b a
  rw [hL, hR]
  exact (reindex_hom_basis q _ (β_ A B).hom (braiding_hom_val A B) _).trans
    (congrArg (stdBasis q (B ⊗ A)) (Fin.finMulCommEquiv_finProdFinEquiv a b))

instance (q : ℂˣ) : (toRegularSingular q).Braided where
  braided A B := by exact braiding_toRegularSingular_compat q A B

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)

instance : (regularSingularEquivalence q hq).functor.Monoidal :=
  Functor.Monoidal.transport (eqToIso (regularSingularEquivalence_functor q hq).symm)

instance : NatTrans.IsMonoidal (eqToIso (regularSingularEquivalence_functor q hq).symm).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport
    (eqToIso (regularSingularEquivalence_functor q hq).symm)

instance : (regularSingularEquivalence q hq).functor.Braided where
  braided := (Functor.LaxBraided.ofNatIso
    (eqToIso (regularSingularEquivalence_functor q hq).symm)).braided

instance : (regularSingularEquivalence q hq).inverse.Braided :=
  (regularSingularEquivalence q hq).inverseBraided

instance : (regularSingularEquivalence q hq).IsMonoidal := by
  let := (regularSingularEquivalence q hq).inverseMonoidal
  infer_instance

end Monoidal

end ConstantDifferenceSystem

end TauCeti
