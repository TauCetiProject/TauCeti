/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.Analysis.Meromorphic.RegularSingular.ConstantCategory
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Symmetric monoidal structure on constant q-difference systems

Kronecker tensor products of invertible matrices and of finitely supported Laurent matrix
intertwiners endow `ConstantDifferenceSystem q` with a symmetric monoidal category structure for
which the realization functor `ConstantDifferenceSystem.toRegularSingular q` is strong monoidal
and braided, and hence for `‖q‖ < 1` the quasi-inverse of `ConstantDifferenceSystem.equivalence`
is strong monoidal. Index pairs are flattened by `finProdFinEquiv`.

The monoidal structure is transported along the faithful realization functor: the comparison
isomorphisms with the tensor products of regular singular modules, given in the standard product
bases, form `CategoryTheory.Monoidal.InducingFunctorData`, from which
`CategoryTheory.Monoidal.induced` builds the monoidal category, and the symmetry is obtained from
the factor swap by `CategoryTheory.BraidedCategory.ofFaithful`.

## Main declarations

* `TauCeti.ConstantDifferenceSystem.kroneckerSystem`,
  `TauCeti.ConstantDifferenceSystem.kroneckerHom`: Kronecker tensor products of constant
  `q`-difference systems and finite-Laurent morphisms, with coefficient lemmas
  `TauCeti.ConstantDifferenceSystem.kroneckerHom_val` and
  `TauCeti.ConstantDifferenceSystem.matrixOfLaurentCoeffs_kroneckerHom`.
* `TauCeti.ConstantDifferenceSystem.inducingFunctorData`: compatibility of `toRegularSingular q`
  with the induced monoidal structure on `ConstantDifferenceSystem q`; its tensor and unit
  comparison maps are computed by `TauCeti.ConstantDifferenceSystem.μ_toRegularSingular_tmul_apply`
  and `TauCeti.ConstantDifferenceSystem.ε_toRegularSingular_one`.
* `TauCeti.ConstantDifferenceSystem.swapIso`,
  `TauCeti.ConstantDifferenceSystem.braiding_toRegularSingular_compat`: the symmetry isomorphism
  and braided structure for `ConstantDifferenceSystem q`.
* `TauCeti.ConstantDifferenceSystem.inverseMonoidal`: strong monoidality of the quasi-inverse
  equivalence for `‖q‖ < 1`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup.
  **36** (2003), 925–968, §2.1.2 (closure of the regular singular modules under tensor products,
  and the tensor structure of the equivalent category of constant systems).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Matrix MonoidalCategory
open TauCeti.FrobeniusModuleCat
open scoped Kronecker ModuleCat.Algebra

namespace TauCeti

open holomorphicStructureSheaf meromorphicGerms

namespace ConstantDifferenceSystem

section Monoidal

/-- Kronecker tensor product of two constant `q`-difference systems, with the index pairs
flattened by `finProdFinEquiv`. -/
@[expose] def kroneckerSystem (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    ConstantDifferenceSystem q :=
  ⟨A.size * B.size,
    GeneralLinearGroup.reindex ℂ finProdFinEquiv (A.matrix.kronecker B.matrix)⟩

@[simp] theorem kroneckerSystem_size (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (kroneckerSystem q A B).size = A.size * B.size := (rfl)

@[simp] theorem kroneckerSystem_matrix (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (kroneckerSystem q A B).matrix =
      GeneralLinearGroup.reindex ℂ finProdFinEquiv (A.matrix.kronecker B.matrix) := (rfl)

private theorem kroneckerHom_spec {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : ℤ) :
    (q : ℂ) ^ k •
        (((f.val.laurentKronecker g.val).mapRange
            (Matrix.reindexLinearEquiv ℂ ℂ finProdFinEquiv finProdFinEquiv) (map_zero _)) k *
          (A₁.matrix.val ⊗ₖ A₂.matrix.val).reindex finProdFinEquiv finProdFinEquiv) =
      (B₁.matrix.val ⊗ₖ B₂.matrix.val).reindex finProdFinEquiv finProdFinEquiv *
        ((f.val.laurentKronecker g.val).mapRange
            (Matrix.reindexLinearEquiv ℂ ℂ finProdFinEquiv finProdFinEquiv) (map_zero _)) k := by
  have hk := (mem_horizontalLaurentSubmodule q (A₁.matrix.val ⊗ₖ A₂.matrix.val)
    (B₁.matrix.val ⊗ₖ B₂.matrix.val) _).mp
      (laurentKronecker_mem_horizontalLaurentSubmodule f.property g.property) k
  rw [Finsupp.mapRange_apply, coe_reindexLinearEquiv, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, submatrix_mul_equiv, ← hk]
  rfl

/-- Kronecker product of morphisms of constant `q`-difference systems. -/
def kroneckerHom {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : kroneckerSystem q A₁ A₂ ⟶ kroneckerSystem q B₁ B₂ :=
  homMk ((f.val.laurentKronecker g.val).mapRange
      (Matrix.reindexLinearEquiv ℂ ℂ finProdFinEquiv finProdFinEquiv) (map_zero _))
    fun k ↦ kroneckerHom_spec f g k

/-- The Laurent family of `kroneckerHom f g` is the Laurent Kronecker product of those of `f` and
`g`, with index pairs flattened by `finProdFinEquiv`. -/
@[simp] theorem kroneckerHom_val {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (kroneckerHom f g).val = (f.val.laurentKronecker g.val).mapRange
      (Matrix.reindexLinearEquiv ℂ ℂ finProdFinEquiv finProdFinEquiv) (map_zero _) :=
  homMk_val _ _

private theorem matrixOfLaurentCoeffs_mapRange_reindex {m n m' n' : Type*}
    (e₁ : m ≃ m') (e₂ : n ≃ n') (F : ℤ →₀ Matrix m n ℂ) :
    matrixOfLaurentCoeffs (F.mapRange (Matrix.reindexLinearEquiv ℂ ℂ e₁ e₂) (map_zero _)) =
      (matrixOfLaurentCoeffs F).reindex e₁ e₂ := by
  classical
  rw [matrixOfLaurentCoeffs_eq_sum, matrixOfLaurentCoeffs_eq_sum,
    Finsupp.support_mapRange_of_injective _ _ (Matrix.reindexLinearEquiv ℂ ℂ e₁ e₂).injective]
  ext i j
  simp [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply]

/-- Evaluating the Laurent family of `kroneckerHom f g` gives the Kronecker product of the
evaluations of `f` and `g`, with index pairs flattened by `finProdFinEquiv`. -/
theorem matrixOfLaurentCoeffs_kroneckerHom {q : ℂˣ}
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    matrixOfLaurentCoeffs (kroneckerHom f g).val =
      (matrixOfLaurentCoeffs f.val ⊗ₖ matrixOfLaurentCoeffs g.val).reindex
        finProdFinEquiv finProdFinEquiv := by
  classical
  rw [kroneckerHom_val, ← matrixOfLaurentCoeffs_laurentKronecker]
  exact matrixOfLaurentCoeffs_mapRange_reindex _ _ _

instance (q : ℂˣ) : MonoidalCategoryStruct (ConstantDifferenceSystem q) where
  tensorObj A B := kroneckerSystem q A B
  whiskerLeft X {_ _} g := kroneckerHom (𝟙 X) g
  whiskerRight f Y := kroneckerHom f (𝟙 Y)
  tensorHom f g := kroneckerHom f g
  tensorUnit := ⟨1, 1⟩
  associator A B C := ofPermIso (finCongr (Nat.mul_assoc A.size B.size C.size))
    (reindex_finProdFinEquiv_kronecker_assoc A.matrix.val B.matrix.val C.matrix.val)
  leftUnitor A := ofPermIso (finCongr (Nat.one_mul A.size))
    (reindex_finProdFinEquiv_one_kronecker A.matrix.val).symm
  rightUnitor A := ofPermIso (finCongr (Nat.mul_one A.size))
    (reindex_finProdFinEquiv_kronecker_one A.matrix.val).symm

/-- The tensor product is the Kronecker product system. -/
theorem tensorObj_eq_kroneckerSystem {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    A ⊗ B = kroneckerSystem q A B := (rfl)

@[simp] theorem tensorObj_size {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).size = A.size * B.size := (rfl)

@[simp] theorem tensorObj_matrix {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).matrix = GeneralLinearGroup.reindex ℂ finProdFinEquiv (A.matrix.kronecker B.matrix) :=
  (rfl)

/-- The tensor product of morphisms is their Kronecker product. -/
@[simp] theorem tensorHom_eq_kroneckerHom {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : f ⊗ₘ g = kroneckerHom f g := (rfl)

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

/-- A composite in the full subcategory acts by composing the underlying linear maps. -/
private theorem comp_hom_apply {X Y Z : (isRegularSingular q).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj.carrier) :
    (f ≫ g).hom.hom.f.hom x = g.hom.hom.f.hom (f.hom.hom.f.hom x) := (rfl)

/-- The basis vector of the tensor unit is `1 : ℂ({z})`. -/
private theorem unitBasis_apply (q : ℂˣ) : unitBasis q () = (1 : meromorphicGerms ℂ 0) := by
  -- The carrier of the tensor unit of `(isRegularSingular q).FullSubcategory` is `ℂ({z})`.
  change Module.Basis.singleton Unit (meromorphicGerms ℂ 0) () = 1
  simp

private def assocEquiv (A B C : ConstantDifferenceSystem q) :
    Fin ((A ⊗ B) ⊗ C).size ≃ Fin (A ⊗ (B ⊗ C)).size :=
  finCongr (Nat.mul_assoc A.size B.size C.size)

private def leftUnitEquiv (A : ConstantDifferenceSystem q) :
    Fin (𝟙_ (ConstantDifferenceSystem q) ⊗ A).size ≃ Fin A.size :=
  finCongr (Nat.one_mul A.size)

private def rightUnitEquiv (A : ConstantDifferenceSystem q) :
    Fin (A ⊗ 𝟙_ (ConstantDifferenceSystem q)).size ≃ Fin A.size :=
  finCongr (Nat.mul_one A.size)

private def tensorProdEquiv (A B : ConstantDifferenceSystem q) :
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
  rfl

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
  -- The realization of `X` is the module of the matrix system `ofConstant q X.matrix`, and
  -- `stdBasis q X` is its standard basis.
  change (MatrixDifferenceSystem.ofConstant q X.matrix).toFrobeniusModule.systemMatrix
    (Pi.basisFun (meromorphicGerms ℂ 0) _) = _
  exact MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _

private theorem tensorUnitIso_frobenius (q : ℂˣ)
    (x : (𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier) :
    let e := (unitBasis q).equiv (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
      (finOneEquiv.symm : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
    e ((𝟙_ (isRegularSingular q).FullSubcategory).obj.frobenius x) =
      ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius (e x) := by
  let b0 := unitBasis q
  let b1 := stdBasis q (𝟙_ (ConstantDifferenceSystem q))
  let e := b0.equiv b1 (finOneEquiv.symm : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
  let r : meromorphicGerms ℂ 0 := x
  have hfr : (𝟙_ (isRegularSingular q).FullSubcategory).obj.frobenius x =
      (𝟙_ (FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom)).frobenius r :=
    rfl
  rw [hfr, FrobeniusModuleCat.tensorUnit_frobenius_apply]
  have hx : x = r • b0 () := by
    -- The carrier of the tensor unit is `ℂ({z})` and `b0 ()` is its basis vector `1`.
    change r = r • Module.Basis.singleton Unit (meromorphicGerms ℂ 0) ()
    simp
  have hxσ : (meromorphicGerms.rescale q) r = (meromorphicGerms.rescale q) r • b0 () := by
    -- The carrier of the tensor unit is `ℂ({z})` and `b0 ()` is its basis vector `1`.
    change (meromorphicGerms.rescale q) r =
      (meromorphicGerms.rescale q) r • Module.Basis.singleton Unit (meromorphicGerms ℂ 0) ()
    simp
  have h1 : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
      (b1 0) = b1 0 := by
    rw [FrobeniusModuleCat.frobenius_basis _ b1 0]
    have hsys : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.systemMatrix b1 =
        1 := by
      rw [stdBasis_systemMatrix, MatrixDifferenceSystem.ofConstant_matrix]
      exact map_one _
    rw [hsys]; simp [Matrix.one_apply]
  have he : e (b0 ()) = b1 0 := (Basis.equiv_apply _ _ _ _).trans rfl
  calc
    e ((meromorphicGerms.rescale q) r)
      = e ((meromorphicGerms.rescale q) r • b0 ()) := by rw [← hxσ]
    _ = (meromorphicGerms.rescale q) r • e (b0 ()) := map_smul e _ _
    _ = (meromorphicGerms.rescale q) r •
        ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
          (e (b0 ())) := by rw [he, h1]
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
        (r • e (b0 ())) := (map_smulₛₗ _ r (e (b0 ()))).symm
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
        (e (r • b0 ())) := by rw [← map_smul e r (b0 ())]
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius (e x) := by
      rw [← hx]

private def tensorUnitIso (q : ℂˣ) :
    𝟙_ (isRegularSingular q).FullSubcategory ≅
      (toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q)) :=
  let e := (unitBasis q).equiv (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
    (finOneEquiv.symm : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMkOfFrobenius e.toModuleIso
    fun x ↦ tensorUnitIso_frobenius q x)

private theorem stdBasis_inv_systemMatrix_const (q : ℂˣ) (X : ConstantDifferenceSystem q)
    (i j : Fin X.size) :
    ((((toRegularSingular q).obj X).obj.systemMatrix (stdBasis q X))⁻¹).val i j =
      algebraMap ℂ (meromorphicGerms ℂ 0) ((X.matrix⁻¹).val i j) := by
  rw [stdBasis_systemMatrix]
  simp [MatrixDifferenceSystem.ofConstant, ← map_inv, Matrix.GeneralLinearGroup.map_apply]

private theorem stdBasis_inv_systemMatrix_kronecker (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a' a : Fin A.size) (b' b : Fin B.size) :
    ((((toRegularSingular q).obj (A ⊗ B)).obj.systemMatrix
        (stdBasis q (A ⊗ B)))⁻¹).val (tensorProdEquiv A B (a', b')) (tensorProdEquiv A B (a, b)) =
      algebraMap ℂ (meromorphicGerms ℂ 0) ((A.matrix⁻¹).val a' a * (B.matrix⁻¹).val b' b) := by
  rw [stdBasis_inv_systemMatrix_const]
  -- By definition of `GeneralLinearGroup.reindex` and `GeneralLinearGroup.kronecker`, the inverse
  -- of `(A ⊗ B).matrix` has underlying matrix the reindexed `(A.matrix⁻¹).val ⊗ₖ (B.matrix⁻¹).val`.
  change algebraMap ℂ _ (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((A.matrix⁻¹).val ⊗ₖ (B.matrix⁻¹).val) (finProdFinEquiv (a', b'))
      (finProdFinEquiv (a, b))) = _
  simp [Matrix.reindex_apply]

private theorem tensorObjIso_frobenius_basis (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    let bAB := stdBasis q (A ⊗ B)
    let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
    let M := ((toRegularSingular q).obj A).obj
    let N := ((toRegularSingular q).obj B).obj
    let P := ((toRegularSingular q).obj (A ⊗ B)).obj
    e ((M ⊗ N).frobenius (tensorBasis A B (a, b))) = P.frobenius (e (tensorBasis A B (a, b))) := by
  intro bAB e M N P
  let bA := stdBasis q A
  let bB := stdBasis q B
  have hE : ∀ a' b', e (bA a' ⊗ₜ[meromorphicGerms ℂ 0] bB b') =
      bAB (tensorProdEquiv A B (a', b')) := fun a' b' ↦
    (congrArg e (Basis.tensorProduct_apply bA bB a' b').symm).trans (Basis.equiv_apply _ _ _ _)
  rw [tensorBasis_apply A B a b]
  -- `tensorBasis_apply` gives `tmulC`, which is by definition the pure tensor in `M ⊗ N`.
  change e ((M ⊗ N).frobenius (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b)) =
    P.frobenius (e (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b))
  rw [hE a b, FrobeniusModuleCat.frobenius_basis P bAB,
    FrobeniusModuleCat.tensor_frobenius_tmul, FrobeniusModuleCat.frobenius_basis M bA a,
    FrobeniusModuleCat.frobenius_basis N bB b]
  have hsum : (∑ x, ((M.systemMatrix bA)⁻¹).val x a • bA x) ⊗ₜ[meromorphicGerms ℂ 0]
      (∑ x, ((N.systemMatrix bB)⁻¹).val x b • bB x) =
      ∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          (bA p.1 ⊗ₜ[meromorphicGerms ℂ 0] bB p.2) := by
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm]
  have hmap : e (∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          (bA p.1 ⊗ₜ[meromorphicGerms ℂ 0] bB p.2)) =
      ∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          bAB (tensorProdEquiv A B p) :=
    (map_sum e _ Finset.univ).trans (Finset.sum_congr rfl fun p _ ↦
      (map_smul e _ _).trans (congrArg _ (hE p.1 p.2)))
  -- State the left side as the pure tensor of the two expanded Frobenius images.
  change e ((∑ x, _) ⊗ₜ[meromorphicGerms ℂ 0] (∑ x, _)) = _
  rw [hsum]
  refine hmap.trans (Fintype.sum_equiv (tensorProdEquiv A B) _ _ fun ⟨a', b'⟩ ↦ ?_)
  dsimp only
  refine congrArg (fun c : meromorphicGerms ℂ 0 ↦ c • bAB (tensorProdEquiv A B (a', b'))) ?_
  rw [stdBasis_inv_systemMatrix_const q A a' a, stdBasis_inv_systemMatrix_const q B b' b,
    stdBasis_inv_systemMatrix_kronecker q A B a' a b' b, map_mul]

private theorem tensorObjIso_frobenius (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (m : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier) :
    let bAB := stdBasis q (A ⊗ B)
    let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
    e (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.frobenius m) =
      ((toRegularSingular q).obj (A ⊗ B)).obj.frobenius (e m) := by
  intro bAB e
  let P := ((toRegularSingular q).obj (A ⊗ B)).obj
  let M := ((toRegularSingular q).obj A).obj
  let N := ((toRegularSingular q).obj B).obj
  -- `M`, `N`, `P` name the underlying difference modules of the realized objects.
  change e ((M ⊗ N).frobenius m) = P.frobenius (e m)
  rw [← (tensorBasis A B).sum_repr m]
  rw [map_sum (M ⊗ N).frobenius, map_sum e, map_sum e, map_sum P.frobenius]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨a, b⟩
  rw [map_smulₛₗ (M ⊗ N).frobenius, map_smul e, map_smul e, map_smulₛₗ P.frobenius,
    tensorObjIso_frobenius_basis q A B a b]

private def tensorObjIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B ≅
      (toRegularSingular q).obj (A ⊗ B) :=
  let bAB := stdBasis q (A ⊗ B)
  let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMkOfFrobenius e.toModuleIso
    fun m ↦ by exact tensorObjIso_frobenius q A B m)

private theorem tensorObjIso_hom_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (m : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier) :
    (tensorObjIso q A B).hom.hom.hom.f.hom m =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)) m := by
  have hf : (tensorObjIso q A B).hom.hom.hom.f =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)).toModuleIso.hom :=
    FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _
  rw [hf]
  rfl

private theorem tensorUnitIso_hom_basis (q : ℂˣ) :
    (tensorUnitIso q).hom.hom.hom.f.hom (unitBasis q ()) =
      stdBasis q (𝟙_ (ConstantDifferenceSystem q)) 0 := by
  have hf : (tensorUnitIso q).hom.hom.hom.f = ((unitBasis q).equiv
      (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
      (finOneEquiv.symm : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)).toModuleIso.hom :=
    FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _
  rw [hf]
  exact (Basis.equiv_apply _ _ _ _).trans rfl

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
  let bA := stdBasis q A
  let bB := stdBasis q B
  let bAB := stdBasis q (A ⊗ B)
  let vF : Fin A.size → meromorphicGerms ℂ 0 := v
  let wF : Fin B.size → meromorphicGerms ℂ 0 := w
  have hv : v' = ∑ a, v' a • bA a := (bA.sum_equivFun vF).symm
  have hw : w' = ∑ b, w' b • bB b := (bB.sum_equivFun wF).symm
  have hE : ∀ a b, ((bA.tensorProduct bB).equiv bAB (tensorProdEquiv A B))
      (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b) = bAB (tensorProdEquiv A B (a, b)) :=
    fun a b ↦ by rw [← Basis.tensorProduct_apply]; exact Basis.equiv_apply _ _ _ _
  have he : ∀ z, res z = ((tensorBasis A B).equiv bAB (tensorProdEquiv A B)) (tmulC v w) z :=
    fun z ↦ congrFun (tensorObjIso_hom_apply q A B (tmulC v w)) z
  rw [he]
  -- `tensorBasis A B` is `bA.tensorProduct bB`, `tmulC v w` is `v' ⊗ₜ w'`, and realized vectors
  -- are functions `Fin _ → ℂ({z})`.
  change ((bA.tensorProduct bB).equiv bAB (tensorProdEquiv A B)) (v' ⊗ₜ w')
    (tensorProdEquiv A B (i, j)) = v' i * w' j
  conv_lhs => rw [hv, hw, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_smul, map_smul, hE]
  -- `bAB` is the standard basis `Pi.basisFun` of `Fin (A ⊗ B).size → ℂ({z})`.
  change (∑ x, ∑ x_1, (w' x_1 * v' x) •
      Pi.basisFun (meromorphicGerms ℂ 0) (Fin (A ⊗ B).size) (tensorProdEquiv A B (x, x_1)))
      (tensorProdEquiv A B (i, j)) = v' i * w' j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [mul_comm]

private theorem tensorObjIso_hom_tmul_basis (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    (tensorObjIso q A B).hom.hom.hom.f.hom (tmulC (stdBasis q A a) (stdBasis q B b)) =
      stdBasis q (A ⊗ B) (tensorProdEquiv A B (a, b)) := by
  rw [← tensorBasis_apply A B a b, tensorObjIso_hom_apply, Basis.equiv_apply]

private theorem ofPermIso_hom_basis (q : ℂˣ) {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h : B.matrix.val = A.matrix.val.reindex e e)
    (a : Fin A.size) :
    ((toRegularSingular q).map (ofPermIso e h).hom).hom.hom.f.hom (stdBasis q A a) =
      stdBasis q B (e a) := by
  funext j
  let j' : Fin B.size := j
  -- `stdBasis` is `Pi.basisFun` and `j` is an index of `Fin B.size`.
  change ((toRegularSingular q).map (ofPermIso e h).hom).hom.hom.f.hom
      (Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) a) j' =
    Pi.basisFun (meromorphicGerms ℂ 0) (Fin B.size) (e a) j'
  rw [toRegularSingular_map_apply (ofPermIso e h).hom
    (Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) a) j']
  simp only [ofPermIso_hom_val, matrixOfLaurentCoeffs_single, zpow_zero, one_smul,
    Pi.basisFun_apply, Matrix.mulVec_single, Pi.single_apply]
  split_ifs with hja <;> simp [hja, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

private theorem toRegularSingular_map_stdBasis_entry (q : ℂˣ)
    {X Y : ConstantDifferenceSystem q} (u : X ⟶ Y) (s : Fin X.size) (t : Fin Y.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom (stdBasis q X s) :
      Fin Y.size → meromorphicGerms ℂ 0) t = matrixOfLaurentCoeffs u.val t s :=
  (toRegularSingular_map_apply u (Pi.basisFun _ _ s) t).trans
    (by simp [Pi.basisFun_apply, Matrix.mulVec_single])

private theorem tensorHom_toRegularSingular_compat (q : ℂˣ)
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (toRegularSingular q).map (f ⊗ₘ g) =
      (tensorObjIso q A₁ A₂).inv ≫
        ((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫
        (tensorObjIso q B₁ B₂).hom := by
  rw [Iso.eq_inv_comp]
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
  -- `f ⊗ₘ g` is `kroneckerHom f g` and `tensorProdEquiv` is `finProdFinEquiv`.
  change matrixOfLaurentCoeffs (kroneckerHom f g).val (finProdFinEquiv (i, j))
      (finProdFinEquiv (a, b)) = _
  rw [matrixOfLaurentCoeffs_kroneckerHom]
  simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]

private theorem associator_hom_basis (q : ℂˣ) (A B C : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) (c : Fin C.size) :
    ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (stdBasis q ((A ⊗ B) ⊗ C) (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))) =
      stdBasis q (A ⊗ (B ⊗ C)) (tensorProdEquiv A (B ⊗ C) (a, tensorProdEquiv B C (b, c))) :=
  (ofPermIso_hom_basis q (A := (A ⊗ B) ⊗ C) (B := A ⊗ (B ⊗ C)) (assocEquiv A B C)
    (reindex_finProdFinEquiv_kronecker_assoc A.matrix.val B.matrix.val C.matrix.val)
    (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))).trans
    (congrArg (stdBasis q (A ⊗ (B ⊗ C))) (TauCeti.finProdFinEquiv_assoc A.size B.size C.size a b c))

private theorem leftUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (stdBasis q (𝟙_ (ConstantDifferenceSystem q) ⊗ A)
          (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))) =
      stdBasis q A a :=
  (ofPermIso_hom_basis q (A := 𝟙_ (ConstantDifferenceSystem q) ⊗ A) (B := A) (leftUnitEquiv A)
    (reindex_finProdFinEquiv_one_kronecker A.matrix.val).symm
    (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))).trans
    (congrArg (stdBasis q A) (TauCeti.finProdFinEquiv_zero_left A.size a))

private theorem rightUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ 𝟙_ (ConstantDifferenceSystem q))
          (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))) =
      stdBasis q A a :=
  (ofPermIso_hom_basis q (A := A ⊗ 𝟙_ (ConstantDifferenceSystem q)) (B := A) (rightUnitEquiv A)
    (reindex_finProdFinEquiv_kronecker_one A.matrix.val).symm
    (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))).trans
    (congrArg (stdBasis q A) (TauCeti.finProdFinEquiv_zero_right A.size a))

private theorem associator_toRegularSingular_compat (q : ℂˣ)
    (A B C : ConstantDifferenceSystem q) :
    (toRegularSingular q).map (α_ A B C).hom =
      (((tensorObjIso q (A ⊗ B) C).symm ≪≫
          tensorIso (tensorObjIso q A B).symm (Iso.refl ((toRegularSingular q).obj C))) ≪≫
        α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
          ((toRegularSingular q).obj C) ≪≫
        tensorIso (Iso.refl ((toRegularSingular q).obj A)) (tensorObjIso q B C) ≪≫
          tensorObjIso q A (B ⊗ C)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    id_tensorHom, Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C),
    hom_inv_whiskerRight_assoc]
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
    (toRegularSingular q).map (λ_ A).hom =
      (((tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).symm ≪≫
          tensorIso (tensorUnitIso q).symm (Iso.refl ((toRegularSingular q).obj A))) ≪≫
        λ_ ((toRegularSingular q).obj A)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((tensorUnitIso q).hom ▷ (toRegularSingular q).obj A),
    hom_inv_whiskerRight_assoc]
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
    (toRegularSingular q).map (ρ_ A).hom =
      (((tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).symm ≪≫
          tensorIso (Iso.refl ((toRegularSingular q).obj A)) (tensorUnitIso q).symm) ≪≫
        ρ_ ((toRegularSingular q).obj A)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
    Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((toRegularSingular q).obj A ◁ (tensorUnitIso q).hom),
    whiskerLeft_hom_inv_assoc]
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

/-- The realization functor `toRegularSingular q` preserves tensor products, unit and structure
isomorphisms via the standard product bases. -/
def inducingFunctorData (q : ℂˣ) :
    Monoidal.InducingFunctorData (toRegularSingular q) where
  μIso A B := tensorObjIso q A B
  εIso := tensorUnitIso q
  whiskerLeft_eq X {_ _} g := by
    have h := tensorHom_toRegularSingular_compat q (𝟙 X) g
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
    exact h
  whiskerRight_eq {_ _} f Y := by
    have h := tensorHom_toRegularSingular_compat q f (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
    exact h
  tensorHom_eq f g := tensorHom_toRegularSingular_compat q f g
  associator_eq A B C := associator_toRegularSingular_compat q A B C
  leftUnitor_eq A := leftUnitor_toRegularSingular_compat q A
  rightUnitor_eq A := rightUnitor_toRegularSingular_compat q A

instance (q : ℂˣ) : MonoidalCategory (ConstantDifferenceSystem q) :=
  Monoidal.induced (toRegularSingular q) (inducingFunctorData q)

instance (q : ℂˣ) : (toRegularSingular q).Monoidal :=
  Monoidal.fromInducedMonoidal (toRegularSingular q) (inducingFunctorData q)

/-- The tensorator of `toRegularSingular q` is the product-basis comparison `tensorObjIso`. -/
private theorem μ_toRegularSingular (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    Functor.LaxMonoidal.μ (toRegularSingular q) A B = (tensorObjIso q A B).hom := (rfl)

/-- The tensorator of `toRegularSingular q` sends a pure tensor `v ⊗ₜ w` to the vector whose
coordinate at the flattened index `finProdFinEquiv (i, j)` is `v i * w j`. -/
theorem μ_toRegularSingular_tmul_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (v : ((toRegularSingular q).obj A).obj.carrier)
    (w : ((toRegularSingular q).obj B).obj.carrier) (i : Fin A.size) (j : Fin B.size) :
    ((Functor.LaxMonoidal.μ (toRegularSingular q) A B).hom.hom.f.hom
        (v ⊗ₜ[meromorphicGerms ℂ 0] w) : Fin (A.size * B.size) → meromorphicGerms ℂ 0)
        (finProdFinEquiv (i, j)) =
      (v : Fin A.size → meromorphicGerms ℂ 0) i * (w : Fin B.size → meromorphicGerms ℂ 0) j :=
  tensorObjIso_hom_tmul_apply q A B v w i j

/-- The unit comparison of `toRegularSingular q` sends the generator `1` of the tensor unit to the
standard basis vector of `Fin 1 → ℂ({z})`. -/
theorem ε_toRegularSingular_one (q : ℂˣ) :
    (Functor.LaxMonoidal.ε (toRegularSingular q)).hom.hom.f.hom (1 : meromorphicGerms ℂ 0) =
      (Pi.single 0 1 : Fin 1 → meromorphicGerms ℂ 0) := by
  have h := tensorUnitIso_hom_basis q
  rw [unitBasis_apply] at h
  exact h.trans (Pi.basisFun_apply _ _ _)

private def swapProdEquiv (A B : ConstantDifferenceSystem q) :
    Fin (A ⊗ B).size ≃ Fin (B ⊗ A).size :=
  finMulCommEquiv

/-- Permutation isomorphism swapping factors in a Kronecker tensor product. -/
def swapIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) : A ⊗ B ≅ B ⊗ A :=
  ofPermIso (swapProdEquiv A B)
    (reindex_finProdFinEquiv_kronecker_comm A.matrix.val B.matrix.val).symm

/-- Realization carries the Kronecker factor swap `swapIso q A B` to the braiding of regular
singular modules, through the tensor comparison maps of `toRegularSingular q`. -/
theorem braiding_toRegularSingular_compat (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    Functor.LaxMonoidal.μ (toRegularSingular q) A B ≫
      (toRegularSingular q).map (swapIso q A B).hom =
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
      ((tensorObjIso q A B).hom ≫ (toRegularSingular q).map (swapIso q A B).hom).hom.hom.f.hom
        (tensorBasis A B (a, b)) =
      ((toRegularSingular q).map (swapIso q A B).hom).hom.hom.f.hom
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
  exact (ofPermIso_hom_basis q _ _ _).trans
    (congrArg (stdBasis q (B ⊗ A)) (finMulCommEquiv_finProdFinEquiv a b))

instance (q : ℂˣ) : BraidedCategory (ConstantDifferenceSystem q) :=
  BraidedCategory.ofFaithful (toRegularSingular q)
    (fun A B ↦ swapIso q A B)
    (fun A B ↦ braiding_toRegularSingular_compat q A B)

instance (q : ℂˣ) : (toRegularSingular q).Braided where
  braided A B := braiding_toRegularSingular_compat q A B

instance (q : ℂˣ) : SymmetricCategory (ConstantDifferenceSystem q) :=
  SymmetricCategory.ofFaithful (toRegularSingular q)

/-- For `‖q‖ < 1`, the quasi-inverse of `equivalence hq` is strong monoidal. -/
@[instance_reducible]
def inverseMonoidal {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) : (equivalence hq).inverse.Monoidal :=
  letI : (equivalence hq).functor.Monoidal := inferInstanceAs ((toRegularSingular q).Monoidal)
  (equivalence hq).inverseMonoidal

end Monoidal

end ConstantDifferenceSystem

end TauCeti
