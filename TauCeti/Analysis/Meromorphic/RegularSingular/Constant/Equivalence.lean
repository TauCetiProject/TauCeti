/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Analysis.Meromorphic.ConstantSystem
public import TauCeti.Analysis.Meromorphic.RegularSingular.Category
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Category
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Reduction
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.ProdFin

/-!
# Equivalence between constant systems and regular singular q-difference modules

For a complex unit `q : ℂˣ`, the functor `ConstantDifferenceSystem.toRegularSingular q` sends a
constant system `A ∈ GLₙ(ℂ)` to the realization of `ofConstant q A` over `ℂ({z})`, and sends a
Laurent intertwining family to the corresponding meromorphic germ matrix. It is additive,
faithful, and strong symmetric monoidal. When `q` has infinite multiplicative order it is full
by the Laurent classification of horizontal maps; when `0 < ‖q‖ < 1` it is also essentially
surjective by constant reduction of regular singular systems, yielding a symmetric monoidal
equivalence `ConstantDifferenceSystem.equivalence hq` and an abelian category structure on
`ConstantDifferenceSystem q`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  Lemma 2.1.3.2 and §2.1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module Matrix
open TauCeti
open scoped Kronecker

namespace TauCeti.ConstantDifferenceSystem

/-- The matrix of a Laurent germ evaluation of a constant system morphism satisfies the horizontal
equation. -/
theorem horizontal_matrixOfLaurentCoeffs {q : ℂˣ}
    {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (meromorphicGerms.matrixOfLaurentCoeffs f.val).map (meromorphicGerms.rescale q) *
        A.matrix.val.map (algebraMap ℂ _) =
      B.matrix.val.map (algebraMap ℂ _) * meromorphicGerms.matrixOfLaurentCoeffs f.val := by
  rw [meromorphicGerms.horizontal_iff_forall_meromorphicLaurentCoeff]
  intro k
  simpa only [meromorphicGerms.meromorphicLaurentCoeff_matrixOfLaurentCoeffs,
    Units.val_zpow_eq_zpow_val] using f.property k

/-- Evaluation of a composite morphism in `ConstantDifferenceSystem q` is the product of the
evaluated meromorphic germ matrices. -/
theorem matrixOfLaurentCoeffs_comp {q : ℂˣ} {A B C : ConstantDifferenceSystem q}
    (f : A ⟶ B) (g : B ⟶ C) :
    meromorphicGerms.matrixOfLaurentCoeffs (f ≫ g).val =
      meromorphicGerms.matrixOfLaurentCoeffs g.val *
        meromorphicGerms.matrixOfLaurentCoeffs f.val :=
  meromorphicGerms.matrixOfLaurentCoeffs_laurentMatrixMul g.val f.val
/-- The realization functor from constant difference systems to regular singular `q`-difference
modules over `ℂ({z})`. -/
@[expose] def toRegularSingular (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory where
  obj A := ⟨(MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule,
    FrobeniusModuleCat.isRegularSingular_iff.mpr
      (MatrixDifferenceSystem.isRegularSingular_ofConstant q A.matrix)⟩
  map {A B} f := ObjectProperty.homMk <|
    (MatrixDifferenceSystem.realization
      (meromorphicGerms.rescale q).toRingEquiv.toRingHom).map
      (MatrixDifferenceSystem.homMk (A := MatrixDifferenceSystem.ofConstant q A.matrix)
        (B := MatrixDifferenceSystem.ofConstant q B.matrix)
        (meromorphicGerms.matrixOfLaurentCoeffs f.val) (horizontal_matrixOfLaurentCoeffs f))
  map_id A := ObjectProperty.hom_ext _ <| (congrArg ((MatrixDifferenceSystem.realization _).map) <|
    MatrixDifferenceSystem.hom_ext <| (MatrixDifferenceSystem.homMk_val _ _).trans <|
      (congrArg meromorphicGerms.matrixOfLaurentCoeffs (id_val A)).trans
        meromorphicGerms.matrixOfLaurentCoeffs_single_zero_one).trans
    (CategoryTheory.Functor.map_id _ _)
  map_comp {A B C} f g := ObjectProperty.hom_ext _ <|
    (congrArg ((MatrixDifferenceSystem.realization _).map) <| MatrixDifferenceSystem.hom_ext <|
      (MatrixDifferenceSystem.homMk_val _ _).trans <| (matrixOfLaurentCoeffs_comp f g).trans <| by
        rw [MatrixDifferenceSystem.comp_val]
        exact congrArg₂ (· * ·)
          (MatrixDifferenceSystem.homMk_val (A := MatrixDifferenceSystem.ofConstant q B.matrix)
            (B := MatrixDifferenceSystem.ofConstant q C.matrix) _ _).symm
          (MatrixDifferenceSystem.homMk_val (A := MatrixDifferenceSystem.ofConstant q A.matrix)
            (B := MatrixDifferenceSystem.ofConstant q B.matrix) _ _).symm).trans
      (CategoryTheory.Functor.map_comp _ _ _)
@[simp] theorem toRegularSingular_obj_obj (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj A).obj =
      (MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule := (rfl)
theorem toRegularSingular_map_hom_hom_f_hom {q : ℂˣ}
    {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (((toRegularSingular q).map f).hom).hom.f.hom =
      (meromorphicGerms.matrixOfLaurentCoeffs f.val).mulVecLin :=
  (MatrixDifferenceSystem.realization_map_hom_f_hom _).trans
    (congrArg Matrix.mulVecLin (MatrixDifferenceSystem.homMk_val _ _))
instance (q : ℂˣ) : (toRegularSingular q).Additive where
  map_add {A B} f g := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    ModuleCat.hom_injective <| LinearMap.ext fun v ↦
      (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom (f + g)) v).trans <|
        (show (meromorphicGerms.matrixOfLaurentCoeffs (f + g).val).mulVecLin v =
            (meromorphicGerms.matrixOfLaurentCoeffs f.val).mulVecLin v +
              (meromorphicGerms.matrixOfLaurentCoeffs g.val).mulVecLin v by
          rw [add_val, map_add, Matrix.mulVecLin_add]; rfl).trans <|
        congrArg₂ (· + ·) (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom f) v).symm
          (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom g) v).symm
instance (q : ℂˣ) : (toRegularSingular q).Faithful where
  map_injective h := hom_ext <| meromorphicGerms.matrixOfLaurentCoeffs_injective <|
    Matrix.mulVecLin_injective <| LinearMap.ext fun v ↦
      (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom _) v).symm.trans <|
        (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom.f.hom) h) v).trans
          (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom _) v)
/-- For a shift `q` of infinite multiplicative order, `toRegularSingular q` is full. -/
theorem full_toRegularSingular {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (toRegularSingular q).Full where
  map_surjective {A B} g := by
    let e := MatrixDifferenceSystem.realizationHomEquiv
      (MatrixDifferenceSystem.ofConstant q A.matrix)
      (MatrixDifferenceSystem.ofConstant q B.matrix)
    let H := e g.hom
    let Hsub : meromorphicGerms.horizontalSubmodule q A.matrix.val B.matrix.val :=
      ⟨H.val, (meromorphicGerms.mem_horizontalSubmodule _ _ _ _).mpr H.property⟩
    let F := meromorphicGerms.horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit
      B.matrix.val Hsub
    let f : A ⟶ B := homMk F.val fun k ↦ by
      simpa only [Units.val_zpow_eq_zpow_val] using
        (meromorphicGerms.mem_horizontalLaurentSubmodule _ _ _ _).mp F.property k
    refine ⟨f, ObjectProperty.hom_ext _ <| e.injective <| MatrixDifferenceSystem.hom_ext ?_⟩
    have hmat : meromorphicGerms.matrixOfLaurentCoeffs f.val = H.val := by
      rw [show f.val = F.val from homMk_val _ _]
      exact (meromorphicGerms.horizontalLaurentEquiv_symm_val q hq _ _ _ F).symm.trans <|
        congrArg Subtype.val ((meromorphicGerms.horizontalLaurentEquiv q hq A.matrix.val
          A.matrix.isUnit B.matrix.val).symm_apply_apply Hsub)
    exact ((congrArg (·.val) (e.apply_symm_apply _)).trans
      (MatrixDifferenceSystem.homMk_val _ _)).trans hmat
/-- For `‖q‖ < 1`, `toRegularSingular q` is essentially surjective. -/
theorem essSurj_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).EssSurj where
  mem_essImage M := by
    obtain ⟨n, C, -, ⟨e⟩⟩ := FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular hq
      (FrobeniusModuleCat.isRegularSingular_iff.mp M.property)
    exact ⟨⟨n, C⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩
/-- For `‖q‖ < 1`, `toRegularSingular q` is an equivalence of categories. -/
theorem isEquivalence_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).IsEquivalence := by
  have hord : ¬ IsOfFinOrder q := fun h ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have h1 : ‖(q : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]
    exact (pow_lt_one₀ (norm_nonneg _) hq hn.ne').ne h1
  exact ⟨inferInstance, full_toRegularSingular hord, essSurj_toRegularSingular hq⟩
/-- The equivalence between constant `q`-difference systems and regular singular `q`-difference
modules over `ℂ({z})` for `0 < ‖q‖ < 1`. -/
def equivalence {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    ConstantDifferenceSystem q ≌ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory :=
  letI := isEquivalence_toRegularSingular hq; (toRegularSingular q).asEquivalence
@[simp] theorem equivalence_functor {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (equivalence hq).functor = toRegularSingular q := (rfl)
/-- For `0 < ‖q‖ < 1`, the category of constant `q`-difference systems is abelian. -/
@[instance_reducible]
def abelian {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) : Abelian (ConstantDifferenceSystem q) := by
  letI : HasFiniteProducts (ConstantDifferenceSystem q) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (equivalence hq).functor⟩
  exact abelianOfEquivalence (equivalence hq).functor
section Monoidal
private def basisEquivIso {R : Type*} [CommRing R] {σ : R →+* R}
    {M N : FrobeniusModuleCat σ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b₁ : Basis ι R M.carrier) (b₂ : Basis κ R N.carrier)
    (φ : ι ≃ κ)
    (h : (M.systemMatrix b₁ : Matrix ι ι R).reindex φ φ = (N.systemMatrix b₂ : Matrix κ κ R)) :
    M ≅ N :=
  FrobeniusModuleCat.isoMk (b₁.equiv b₂ φ).toModuleIso <|
    (FrobeniusModuleCat.map_comp_linearization_hom_iff_toMatrix b₁ b₂ _).mpr <| by
      have hmat : LinearMap.toMatrix b₁ b₂ (b₁.equiv b₂ φ).toModuleIso.hom.hom =
          φ.symm.toPEquiv.toMatrix := by
        ext j i; by_cases hij : φ i = j <;>
          simp [LinearMap.toMatrix_apply, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
            hij, eq_comm, Equiv.eq_symm_apply]
      rw [hmat, show φ.symm.toPEquiv.toMatrix.map σ = φ.symm.toPEquiv.toMatrix by
          ext j i; simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply],
        PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← h]
      ext j i; simp [Matrix.reindex_apply]

private theorem basisEquivIso_inv_apply {R : Type*} [CommRing R] {σ : R →+* R}
    {M N : FrobeniusModuleCat σ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b₁ : Basis ι R M.carrier) (b₂ : Basis κ R N.carrier)
    (φ : ι ≃ κ) (h) (k : κ) :
    (basisEquivIso b₁ b₂ φ h).inv.hom.f.hom (b₂ k) = b₁ (φ.symm k) := by
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (FrobeniusModuleCat.isoMk_inv_hom_f _ _)) (b₂ k)).trans ?_
  change (b₁.equiv b₂ φ).symm (b₂ k) = b₁ (φ.symm k)
  rw [Basis.equiv_symm, Basis.equiv_apply]
/-- The standard coordinate basis of the realization of a constant difference system. -/
@[expose] def coordBasis (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    Basis (Fin A.size) (meromorphicGerms ℂ 0) ((toRegularSingular q).obj A).obj.carrier :=
  Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size)
private abbrev unitBasis (q : ℂˣ) : Basis Unit (meromorphicGerms ℂ 0)
    (𝟙_ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory).obj.carrier :=
  Basis.singleton Unit (meromorphicGerms ℂ 0)
/-- The unit comparison isomorphism for `toRegularSingular q`. -/
def tensorUnitIso (q : ℂˣ) :
    (toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q)) ≅
      𝟙_ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory :=
  ObjectProperty.isoMk _ <| basisEquivIso (coordBasis q (𝟙_ _)) (unitBasis q) finOneEquiv <| by
    have h1 : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.systemMatrix
        (coordBasis q (𝟙_ _)) =
        (MatrixDifferenceSystem.ofConstant q (𝟙_ (ConstantDifferenceSystem q)).matrix).matrix :=
      MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _
    have h2 : (𝟙_ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory).obj.systemMatrix
        (unitBasis q) = 1 := FrobeniusModuleCat.systemMatrix_tensorUnit
    rw [h1, h2]; ext i j; simp [Matrix.reindex_apply]
private theorem tensorObjIso_cond (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (((toRegularSingular q).obj (A ⊗ B)).obj.systemMatrix (coordBasis q (A ⊗ B)) :
        Matrix (Fin (A ⊗ B).size) (Fin (A ⊗ B).size) (meromorphicGerms ℂ 0)).reindex
        finProdFinEquiv.symm finProdFinEquiv.symm =
      (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.systemMatrix
        ((coordBasis q A).tensorProduct (coordBasis q B)) :
        Matrix (Fin A.size × Fin B.size) (Fin A.size × Fin B.size) (meromorphicGerms ℂ 0)) := by
  have hsys (C : ConstantDifferenceSystem q) :
      ((toRegularSingular q).obj C).obj.systemMatrix (coordBasis q C) =
        Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C.matrix :=
    (MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _).trans
      (MatrixDifferenceSystem.ofConstant_matrix q C.matrix)
  have h2 : (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.systemMatrix
      ((coordBasis q A).tensorProduct (coordBasis q B)) :
        Matrix (Fin A.size × Fin B.size) (Fin A.size × Fin B.size) (meromorphicGerms ℂ 0)) =
      ((Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) A.matrix).val ⊗ₖ
        (Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) B.matrix).val) :=
    (FrobeniusModuleCat.coe_systemMatrix_tensorObj (coordBasis q A) (coordBasis q B)).trans <| by
      rw [hsys A, hsys B]
  rw [hsys (A ⊗ B), h2]
  exact Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]
/-- The tensor product comparison isomorphism for `toRegularSingular q`. -/
def tensorObjIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (toRegularSingular q).obj (A ⊗ B) ≅
      (toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B :=
  ObjectProperty.isoMk _ <| basisEquivIso (coordBasis q (A ⊗ B))
    ((coordBasis q A).tensorProduct (coordBasis q B)) finProdFinEquiv.symm
    (tensorObjIso_cond q A B)
private theorem comp_apply_hom {q : ℂˣ}
    {X Y Z : (FrobeniusModuleCat.isRegularSingular q).FullSubcategory}
    (u : X ⟶ Y) (v : Y ⟶ Z) (x) : (u ≫ v).hom.hom.f.hom x = v.hom.hom.f.hom (u.hom.hom.f.hom x) :=
  rfl
@[simp] private theorem tensorUnitIso_inv_apply (q : ℂˣ) (u : Unit) :
    (tensorUnitIso q).inv.hom.hom.f.hom (unitBasis q u) =
      coordBasis q (𝟙_ _) (finOneEquiv.symm u) :=
  basisEquivIso_inv_apply (coordBasis q (𝟙_ _)) (unitBasis q) finOneEquiv _ u
@[simp] private theorem tensorObjIso_inv_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    (tensorObjIso q A B).inv.hom.hom.f.hom
      (coordBasis q A a ⊗ₜ[meromorphicGerms ℂ 0] coordBasis q B b) =
      coordBasis q (A ⊗ B) (finProdFinEquiv (a, b)) := by
  rw [← Basis.tensorProduct_apply]; unfold tensorObjIso
  exact basisEquivIso_inv_apply _ _ _ _ (a, b)
private theorem basis_map_apply {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (f : A ⟶ B) (j : Fin A.size) :
    (((toRegularSingular q).map f).hom).hom.f.hom (coordBasis q A j) =
      ∑ i : Fin B.size, meromorphicGerms.matrixOfLaurentCoeffs f.val i j • coordBasis q B i :=
  (DFunLike.congr_fun (toRegularSingular_map_hom_hom_f_hom f) (coordBasis q A j)).trans <|
    show (meromorphicGerms.matrixOfLaurentCoeffs f.val).mulVecLin
        (Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) j) =
        ∑ i : Fin B.size, meromorphicGerms.matrixOfLaurentCoeffs f.val i j •
          Pi.basisFun (meromorphicGerms ℂ 0) (Fin B.size) i from funext fun i ↦ by
      rw [Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
        Matrix.col_apply, Finset.sum_apply]
      simp [Pi.basisFun_apply, Pi.single_apply]
private theorem map_perm_apply {q : ℂˣ} {A B : ConstantDifferenceSystem q} (f : A ⟶ B)
    (e : Fin A.size ≃ Fin B.size) (hf : f.val = Finsupp.single 0 e.symm.toPEquiv.toMatrix)
    (j : Fin A.size) :
    (((toRegularSingular q).map f).hom).hom.f.hom (coordBasis q A j) = coordBasis q B (e j) := by
  rw [basis_map_apply, hf, meromorphicGerms.matrixOfLaurentCoeffs_single]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]
private theorem map_tmul_perm {q : ℂˣ} {A B C : ConstantDifferenceSystem q}
    (f : A ⊗ B ⟶ C) (e : Fin (A ⊗ B).size ≃ Fin C.size)
    (hf : f.val = Finsupp.single 0 e.symm.toPEquiv.toMatrix) (a : Fin A.size) (b : Fin B.size) :
    ((toRegularSingular q).map f).hom.hom.f.hom
      ((tensorObjIso q A B).inv.hom.hom.f.hom
        (coordBasis q A a ⊗ₜ[meromorphicGerms ℂ 0] coordBasis q B b)) =
      coordBasis q C (e (finProdFinEquiv (a, b))) :=
  (congrArg ((toRegularSingular q).map f).hom.hom.f.hom
    (tensorObjIso_inv_apply q A B a b)).trans (map_perm_apply f e hf _)
private theorem map_sum_tmul_sum {R M N P ι₁ ι₂ : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P] [Fintype ι₁] [Fintype ι₂]
    (L : TensorProduct R M N →ₗ[R] P) (c₁ : ι₁ → R) (c₂ : ι₂ → R) (u : ι₁ → M) (v : ι₂ → N) :
    L ((∑ i, c₁ i • u i) ⊗ₜ[R] (∑ j, c₂ j • v j)) =
      ∑ i, ∑ j, (c₁ i * c₂ j) • L (u i ⊗ₜ[R] v j) := by
  rw [TensorProduct.sum_tmul, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.smul_tmul_smul, map_smul]
private theorem tensorObjIso_inv_natural {q : ℂˣ} {A₁ A₂ B₁ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    ((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫ (tensorObjIso q A₂ B₂).inv =
      (tensorObjIso q A₁ B₁).inv ≫ (toRegularSingular q).map (f ⊗ₘ g) :=
  ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| ModuleCat.hom_injective <|
    ((coordBasis q A₁).tensorProduct (coordBasis q B₁)).ext fun ⟨a, b⟩ ↦ by
      rw [Basis.tensorProduct_apply]
      refine (comp_apply_hom _ _ _).trans (Eq.trans ?_ (comp_apply_hom _ _ _).symm)
      have hmap : (((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g).hom).hom.f.hom
          (coordBasis q A₁ a ⊗ₜ[meromorphicGerms ℂ 0] coordBasis q B₁ b) =
          (((toRegularSingular q).map f).hom.hom.f.hom (coordBasis q A₁ a)) ⊗ₜ
            (((toRegularSingular q).map g).hom.hom.f.hom (coordBasis q B₁ b)) := by
        rw [show ((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g).hom =
            ((toRegularSingular q).map f).hom ⊗ₘ ((toRegularSingular q).map g).hom from rfl,
          FrobeniusModuleCat.tensorHom_hom_f]; rfl
      rw [hmap, basis_map_apply, basis_map_apply, tensorObjIso_inv_apply, basis_map_apply]
      refine (map_sum_tmul_sum (tensorObjIso q A₂ B₂).inv.hom.hom.f.hom _ _ _ _).trans ?_
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans
        ((Fintype.sum_prod_type fun p : Fin A₂.size × Fin B₂.size ↦
          meromorphicGerms.matrixOfLaurentCoeffs (f ⊗ₘ g).val (finProdFinEquiv p)
            (finProdFinEquiv (a, b)) • coordBasis q (A₂ ⊗ B₂) (finProdFinEquiv p)).symm.trans
          (Equiv.sum_comp finProdFinEquiv fun k ↦
            meromorphicGerms.matrixOfLaurentCoeffs (f ⊗ₘ g).val k
              (finProdFinEquiv (a, b)) • coordBasis q (A₂ ⊗ B₂) k))
      refine (congrArg (fun x ↦ (meromorphicGerms.matrixOfLaurentCoeffs f.val i a *
          meromorphicGerms.matrixOfLaurentCoeffs g.val j b) • x)
        (tensorObjIso_inv_apply q A₂ B₂ i j)).trans ?_
      rw [tensorHom_val, meromorphicGerms.matrixOfLaurentCoeffs_mapRange_reindex,
        meromorphicGerms.matrixOfLaurentCoeffs_laurentKronecker]
      simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]
private theorem whiskerR_tmul {q : ℂˣ}
    {X Y : (FrobeniusModuleCat.isRegularSingular q).FullSubcategory} (f : X ⟶ Y)
    (Z : (FrobeniusModuleCat.isRegularSingular q).FullSubcategory) (x : X.obj.carrier)
    (z : Z.obj.carrier) :
    (f ▷ Z).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] z) = f.hom.hom.f.hom x ⊗ₜ z := by
  rw [show (f ▷ Z).hom = f.hom ▷ Z.obj from rfl, FrobeniusModuleCat.whiskerRight_hom_f]; rfl
private theorem whiskerL_tmul {q : ℂˣ}
    (X : (FrobeniusModuleCat.isRegularSingular q).FullSubcategory)
    {Y Z : (FrobeniusModuleCat.isRegularSingular q).FullSubcategory} (g : Y ⟶ Z)
    (x : X.obj.carrier) (y : Y.obj.carrier) :
    (X ◁ g).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y) = x ⊗ₜ g.hom.hom.f.hom y := by
  rw [show (X ◁ g).hom = X.obj ◁ g.hom from rfl, FrobeniusModuleCat.whiskerLeft_hom_f]; rfl

private theorem toRegularSingular_associativity (q : ℂˣ) (A B C : ConstantDifferenceSystem q) :
    ((tensorObjIso q A B).inv ▷ (toRegularSingular q).obj C) ≫
      (tensorObjIso q (A ⊗ B) C).inv ≫ (toRegularSingular q).map (α_ A B C).hom =
      (α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
          ((toRegularSingular q).obj C)).hom ≫
        ((toRegularSingular q).obj A ◁ (tensorObjIso q B C).inv) ≫
        (tensorObjIso q A (B ⊗ C)).inv :=
  ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| ModuleCat.hom_injective <|
    (((coordBasis q A).tensorProduct (coordBasis q B)).tensorProduct
      (coordBasis q C)).ext fun ⟨⟨a, b⟩, c⟩ ↦ by
      rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply]
      refine (comp_apply_hom _ _ _).trans <| (congrArg _ (comp_apply_hom _ _ _)).trans <|
        Eq.trans ?_ ((comp_apply_hom _ _ _).trans (congrArg _ (comp_apply_hom _ _ _))).symm
      have hα : ((α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
          ((toRegularSingular q).obj C)).hom.hom).hom.f.hom
          ((coordBasis q A a ⊗ₜ coordBasis q B b) ⊗ₜ coordBasis q C c) =
          coordBasis q A a ⊗ₜ (coordBasis q B b ⊗ₜ coordBasis q C c) := by
        rw [show (α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
            ((toRegularSingular q).obj C)).hom.hom =
            (α_ ((toRegularSingular q).obj A).obj ((toRegularSingular q).obj B).obj
              ((toRegularSingular q).obj C).obj).hom from rfl,
          FrobeniusModuleCat.associator_hom_hom_f]; rfl
      exact ((congrArg ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom <|
        congrArg (tensorObjIso q (A ⊗ B) C).inv.hom.hom.f.hom <|
          (whiskerR_tmul _ _ _ _).trans <| congrArg (· ⊗ₜ coordBasis q C c)
            (tensorObjIso_inv_apply q A B a b)).trans <|
        (map_tmul_perm (α_ A B C).hom _ (associator_hom_val A B C) _ c).trans
          (congrArg (coordBasis q (A ⊗ (B ⊗ C))) (by ext; simp; ring))).trans
        ((congrArg (tensorObjIso q A (B ⊗ C)).inv.hom.hom.f.hom <|
          (congrArg ((toRegularSingular q).obj A ◁ (tensorObjIso q B C).inv).hom.hom.f.hom
            hα).trans <| (whiskerL_tmul _ _ _ _).trans <| congrArg (coordBasis q A a ⊗ₜ ·)
              (tensorObjIso_inv_apply q B C b c)).trans
          (tensorObjIso_inv_apply q A (B ⊗ C) a _)).symm

private theorem toRegularSingular_left_unitality (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (λ_ ((toRegularSingular q).obj A)).hom =
      ((tensorUnitIso q).inv ▷ (toRegularSingular q).obj A) ≫
        (tensorObjIso q (𝟙_ _) A).inv ≫ (toRegularSingular q).map (λ_ A).hom :=
  ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| ModuleCat.hom_injective <| by
    rw [show (λ_ ((toRegularSingular q).obj A)).hom.hom =
        (λ_ ((toRegularSingular q).obj A).obj).hom from rfl,
      FrobeniusModuleCat.leftUnitor_hom_hom_f]
    exact ((unitBasis q).tensorProduct (coordBasis q A)).ext fun ⟨u, a⟩ ↦ by
      rw [Basis.tensorProduct_apply]
      refine Eq.trans ?_ ((comp_apply_hom _ _ _).trans (congrArg _ (comp_apply_hom _ _ _))).symm
      exact ((congrArg (fun x ↦ (λ_ ((toRegularSingular q).obj A).obj.carrier).hom
          (x ⊗ₜ[meromorphicGerms ℂ 0] coordBasis q A a))
        (Basis.singleton_apply Unit (meromorphicGerms ℂ 0) u)).trans <|
        (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans (one_smul _ _)).trans
        ((congrArg ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom <|
          congrArg (tensorObjIso q (𝟙_ _) A).inv.hom.hom.f.hom <|
            (whiskerR_tmul _ _ _ _).trans <| congrArg (· ⊗ₜ coordBasis q A a)
              (tensorUnitIso_inv_apply q u)).trans <|
          (map_tmul_perm (λ_ A).hom _ (leftUnitor_hom_val A) _ a).trans
            (congrArg (coordBasis q A) (by ext; simp [finOneEquiv]))).symm
instance (q : ℂˣ) : (toRegularSingular q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (tensorUnitIso q).symm
      μIso := fun A B ↦ (tensorObjIso q A B).symm
      μIso_hom_natural_left := fun f B ↦ by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
          Iso.symm_hom, Iso.symm_hom]
        simpa [CategoryTheory.Functor.map_id] using tensorObjIso_inv_natural f (𝟙 B)
      μIso_hom_natural_right := fun {X Y Z} g ↦ by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          Iso.symm_hom, Iso.symm_hom]
        simpa [CategoryTheory.Functor.map_id] using tensorObjIso_inv_natural (𝟙 Z) g
      associativity := fun _ _ _ ↦ by exact toRegularSingular_associativity q _ _ _
      left_unitality := fun _ ↦ by exact toRegularSingular_left_unitality q _
      right_unitality := fun A ↦
        ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| ModuleCat.hom_injective <| by
          rw [show (ρ_ ((toRegularSingular q).obj A)).hom.hom =
              (ρ_ ((toRegularSingular q).obj A).obj).hom from rfl,
            FrobeniusModuleCat.rightUnitor_hom_hom_f]
          exact ((coordBasis q A).tensorProduct (unitBasis q)).ext fun ⟨a, u⟩ ↦ by
            rw [Basis.tensorProduct_apply]
            refine Eq.trans ?_
              ((comp_apply_hom _ _ _).trans (congrArg _ (comp_apply_hom _ _ _))).symm
            exact ((congrArg (fun x ↦ (ρ_ ((toRegularSingular q).obj A).obj.carrier).hom
                (coordBasis q A a ⊗ₜ[meromorphicGerms ℂ 0] x))
              (Basis.singleton_apply Unit (meromorphicGerms ℂ 0) u)).trans <|
              (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _).trans (one_smul _ _)).trans
              ((congrArg ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom <|
                congrArg (tensorObjIso q A (𝟙_ _)).inv.hom.hom.f.hom <|
                  (whiskerL_tmul _ _ _ _).trans <| congrArg (coordBasis q A a ⊗ₜ ·)
                    (tensorUnitIso_inv_apply q u)).trans <|
                (map_tmul_perm (ρ_ A).hom _ (rightUnitor_hom_val A) a _).trans
                  (congrArg (coordBasis q A) (by ext; simp [finOneEquiv]))).symm }

instance (q : ℂˣ) : (toRegularSingular q).Braided where
  braided A B :=
    ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| ModuleCat.hom_injective <|
      ((coordBasis q A).tensorProduct (coordBasis q B)).ext fun ⟨a, b⟩ ↦ by
        rw [Basis.tensorProduct_apply]
        refine (comp_apply_hom _ _ _).trans (Eq.trans ?_ (comp_apply_hom _ _ _).symm)
        have hβ :
            ((β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom).hom.hom.f.hom
            (coordBasis q A a ⊗ₜ coordBasis q B b) = coordBasis q B b ⊗ₜ coordBasis q A a := by
          rw [show ((β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom).hom =
              (β_ ((toRegularSingular q).obj A).obj ((toRegularSingular q).obj B).obj).hom from rfl,
            FrobeniusModuleCat.braiding_hom_hom_f]; rfl
        exact ((map_tmul_perm (β_ A B).hom _ (braiding_hom_val A B) a b).trans <|
          congrArg (coordBasis q (B ⊗ A)) (Fin.finMulCommEquiv_finProdFinEquiv a b)).trans
          ((congrArg (tensorObjIso q B A).inv.hom.hom.f.hom hβ).trans
            (tensorObjIso_inv_apply q B A b a)).symm

instance equivalenceFunctorBraided {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (equivalence hq).functor.Braided := inferInstanceAs (toRegularSingular q).Braided
instance equivalenceInverseMonoidal {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (equivalence hq).inverse.Monoidal := (equivalence hq).inverseMonoidal
instance equivalenceInverseBraided {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (equivalence hq).inverse.Braided where
  braided X Y := (equivalence hq).functor.map_injective <| by
    let e := equivalence hq
    rw [← cancel_mono (e.counit.app (Y ⊗ X)), CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    change e.functor.map (Functor.LaxMonoidal.μ e.inverse X Y) ≫
        (e.inverse ⋙ e.functor).map (β_ X Y).hom ≫ e.counit.app (Y ⊗ X) = _
    rw [e.counit.naturality (β_ X Y).hom,
      e.functor_map_μ_inverse_comp_counit_app_tensor_assoc X Y,
      e.functor_map_μ_inverse_comp_counit_app_tensor Y X,
      CategoryTheory.Functor.id_map, BraidedCategory.braiding_naturality,
      CategoryTheory.Functor.map_braiding_assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc]

end Monoidal

end TauCeti.ConstantDifferenceSystem
