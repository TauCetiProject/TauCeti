/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Analysis.Meromorphic.ConstantSystem
public import TauCeti.Analysis.Meromorphic.RegularSingular.Category
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The category of constant q-difference systems

For a complex unit `q`, constant `q`-difference systems `C ∈ GLₙ(ℂ)` form a preadditive category
`ConstantDifferenceSystem q` whose morphisms are finitely supported Laurent matrix families
`F : ℤ →₀ Matrix m n ℂ` satisfying `q ^ k • (F k * C) = D * F k` in every degree `k : ℤ`,
composed by Laurent convolution.

Evaluating Laurent sums embeds `ConstantDifferenceSystem q` additively and faithfully into
regular singular `q`-difference modules `(isRegularSingular q).FullSubcategory`. For infinite-order
`q` (in particular whenever `‖q‖ < 1`) this functor is full by Laurent coefficient comparison
(`TauCeti.meromorphicGerms.horizontalLaurentEquiv`), and for `‖q‖ < 1` it is essentially
surjective by constant reduction, giving an equivalence of categories. Transferring along this
equivalence endows `ConstantDifferenceSystem q` with an abelian structure and an exact
equivalence (while the symmetric monoidal structure via Kronecker products is developed in
`TauCeti.Analysis.Meromorphic.RegularSingular.ConstantMonoidal`).

## Main declarations

* `TauCeti.ConstantDifferenceSystem`: constant `q`-difference systems with finite-Laurent
  intertwiners as morphisms.
* `TauCeti.ConstantDifferenceSystem.toRegularSingular`: the realization functor into regular
  singular `q`-difference modules, additive, faithful, full for infinite-order `q`, and
  an equivalence for `‖q‖ < 1`.
* `TauCeti.ConstantDifferenceSystem.equivalence`, `TauCeti.ConstantDifferenceSystem.abelian`:
  the transferred equivalence and abelian structure for `‖q‖ < 1`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Matrix
open TauCeti.FrobeniusModuleCat
open scoped ModuleCat.Algebra

namespace TauCeti

open holomorphicStructureSheaf meromorphicGerms

/-- Convolution of finitely supported Laurent matrix families. -/
def laurentMul {m n l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n ℂ) (G : ℤ →₀ Matrix n l ℂ) : ℤ →₀ Matrix m l ℂ :=
  F.sum fun i A ↦ G.sum fun j B ↦ Finsupp.single (i + j) (A * B)

private theorem matrixOfLaurentCoeffs_laurentMul {m n l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n ℂ) (G : ℤ →₀ Matrix n l ℂ) :
    matrixOfLaurentCoeffs (laurentMul F G) =
      matrixOfLaurentCoeffs F * matrixOfLaurentCoeffs G := by
  classical
  rw [laurentMul, Finsupp.sum, map_sum]
  simp only [Finsupp.sum, map_sum, matrixOfLaurentCoeffs_single,
    _root_.zpow_add₀ (coordinate_ne_zero (0 : ℂ)), mul_smul]
  rw [matrixOfLaurentCoeffs_eq_sum F, matrixOfLaurentCoeffs_eq_sum G, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul]

private theorem matrixOfLaurentCoeffs_injective {m n : Type*} :
    Function.Injective (matrixOfLaurentCoeffs (K := ℂ) (m := m) (n := n)) := by
  intro F G h
  ext k i j
  have hk := congrArg (fun M ↦ meromorphicLaurentCoeff M k i j) h
  simpa only [meromorphicLaurentCoeff_matrixOfLaurentCoeffs] using hk

/-- Degree-`k` matrix entry of the Laurent convolution `laurentMul F G`. -/
theorem laurentMul_apply {m n l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n ℂ) (G : ℤ →₀ Matrix n l ℂ) (k : ℤ) :
    laurentMul F G k = ∑ i ∈ F.support, F i * G (k - i) := by
  rw [← meromorphicLaurentCoeff_matrixOfLaurentCoeffs (laurentMul F G) k,
    matrixOfLaurentCoeffs_laurentMul, meromorphicLaurentCoeff_matrixOfLaurentCoeffs_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]

private theorem laurentMul_assoc {m n l p : Type*} [Fintype n] [Fintype l]
    (F : ℤ →₀ Matrix m n ℂ) (G : ℤ →₀ Matrix n l ℂ) (H : ℤ →₀ Matrix l p ℂ) :
    laurentMul (laurentMul F G) H = laurentMul F (laurentMul G H) := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, Matrix.mul_assoc]

private theorem laurentMul_single_zero_one {m n : Type*} [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n ℂ) : laurentMul F (Finsupp.single 0 1) = F := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, matrixOfLaurentCoeffs_single, zpow_zero,
    Matrix.map_one _ (map_zero _) (map_one _), one_smul, Matrix.mul_one]

private theorem single_zero_one_laurentMul {m n : Type*} [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n ℂ) : laurentMul (Finsupp.single 0 1) F = F := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, matrixOfLaurentCoeffs_single, zpow_zero,
    Matrix.map_one _ (map_zero _) (map_one _), one_smul, Matrix.one_mul]

private theorem laurentMul_add {m n l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n ℂ) (G H : ℤ →₀ Matrix n l ℂ) :
    laurentMul F (G + H) = laurentMul F G + laurentMul F H := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, map_add, Matrix.mul_add]

private theorem add_laurentMul {m n l : Type*} [Fintype n]
    (F G : ℤ →₀ Matrix m n ℂ) (H : ℤ →₀ Matrix n l ℂ) :
    laurentMul (F + G) H = laurentMul F H + laurentMul G H := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, map_add, Matrix.add_mul]

private theorem laurentMul_intertwines {q : ℂˣ} {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    {A : Matrix l l ℂ} {B : Matrix n n ℂ} {C : Matrix m m ℂ}
    {F : ℤ →₀ Matrix m n ℂ} {G : ℤ →₀ Matrix n l ℂ}
    (hF : F ∈ horizontalLaurentSubmodule q B C) (hG : G ∈ horizontalLaurentSubmodule q A B) :
    laurentMul F G ∈ horizontalLaurentSubmodule q A C := by
  rw [mem_horizontalLaurentSubmodule] at hF hG ⊢
  intro k
  rw [laurentMul_apply, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hF i
  have h2 := hG (k - i)
  have hpow : (q : ℂ) ^ k = (q : ℂ) ^ i * (q : ℂ) ^ (k - i) := by
    rw [← zpow_add₀ q.ne_zero, add_sub_cancel]
  calc
    (q : ℂ) ^ k • (F i * G (k - i) * A)
      = (q : ℂ) ^ i • (F i * ((q : ℂ) ^ (k - i) • (G (k - i) * A))) := by
        rw [hpow, mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((q : ℂ) ^ i • (F i * B)) * G (k - i) := by
        rw [h2, ← Matrix.mul_assoc, ← Matrix.smul_mul]
    _ = C * (F i * G (k - i)) := by
        rw [h1, Matrix.mul_assoc]

/-- Permutation-like `(β × α)`-matrix corresponding to an equivalence `e : α ≃ β`. -/
def equivMatrix {α β : Type*} (e : α ≃ β) : Matrix β α ℂ :=
  open scoped Classical in Matrix.of fun b a ↦ if e a = b then 1 else 0

@[simp] theorem equivMatrix_apply {α β : Type*} (e : α ≃ β) (b : β) (a : α)
    [Decidable (e a = b)] :
    equivMatrix e b a = if e a = b then 1 else 0 := by
  classical
  simp only [equivMatrix, Matrix.of_apply]
  split_ifs <;> rfl

private theorem equivMatrix_mul_equivMatrix_symm {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) : equivMatrix e * equivMatrix e.symm = 1 := by
  classical
  ext b₁ b₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₂)]
  · simp [equivMatrix, Matrix.one_apply, eq_comm]
  · intro x _ hx
    simp [equivMatrix, hx.symm]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private theorem equivMatrix_symm_mul_equivMatrix {α β : Type*} [Fintype β] [DecidableEq α]
    (e : α ≃ β) : equivMatrix e.symm * equivMatrix e = 1 :=
  equivMatrix_mul_equivMatrix_symm e.symm

private theorem equivMatrix_intertwines {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    equivMatrix e * A = A.reindex e e * equivMatrix e := by
  classical
  ext b a
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (e.symm b),
    Finset.sum_eq_single (e a)]
  · simp [equivMatrix, Matrix.reindex_apply]
  · intro y _ hy
    simp [equivMatrix, hy.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro x _ hx
    simp [equivMatrix, show e x ≠ b from fun h ↦ hx (e.eq_symm_apply.mpr h)]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- A constant `q`-difference system `C ∈ GLₙ(ℂ)` as an object of the constant category. -/
@[ext] structure ConstantDifferenceSystem (q : ℂˣ) where
  /-- The dimension of the constant system. -/
  size : ℕ
  /-- The invertible constant coefficient matrix. -/
  matrix : GL (Fin size) ℂ

namespace ConstantDifferenceSystem

section Category

variable {q : ℂˣ}

/-- Morphisms between constant `q`-difference systems are finitely supported Laurent families of
matrices satisfying `q ^ k • (F k * A) = B * F k` in every degree `k : ℤ`. -/
abbrev Hom (A B : ConstantDifferenceSystem q) :=
  ↥(horizontalLaurentSubmodule q A.matrix.val B.matrix.val)

instance : Category (ConstantDifferenceSystem q) where
  Hom := Hom
  id A := ⟨Finsupp.single 0 1, by
    rw [mem_horizontalLaurentSubmodule]
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]⟩
  comp f g := ⟨laurentMul g.val f.val, by exact laurentMul_intertwines g.property f.property⟩
  id_comp f := by exact Subtype.ext (laurentMul_single_zero_one f.val)
  comp_id f := by exact Subtype.ext (single_zero_one_laurentMul f.val)
  assoc _ _ _ := by exact Subtype.ext (laurentMul_assoc _ _ _).symm

/-- Construct a morphism of constant systems from a finitely supported Laurent family. -/
def homMk {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) ℂ)
    (hF : ∀ k : ℤ, (q : ℂ) ^ k • (F k * A.matrix.val) = B.matrix.val * F k) : A ⟶ B :=
  ⟨F, (mem_horizontalLaurentSubmodule q A.matrix.val B.matrix.val F).mpr hF⟩

@[simp] theorem homMk_val {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) ℂ) (hF) :
    (homMk (A := A) (B := B) F hF).val = F := (rfl)

/-- Two morphisms of constant systems agree if their underlying Laurent families agree. -/
@[ext] theorem hom_ext {A B : ConstantDifferenceSystem q} {f g : A ⟶ B}
    (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (A : ConstantDifferenceSystem q) :
    (𝟙 A : A ⟶ A).val = Finsupp.single 0 1 := (rfl)

@[simp] theorem comp_val_apply {A B C : ConstantDifferenceSystem q} (f : A ⟶ B) (g : B ⟶ C)
    (k : ℤ) : (f ≫ g).val k = ∑ i ∈ g.val.support, g.val i * f.val (k - i) :=
  laurentMul_apply g.val f.val k

theorem matrixOfLaurentCoeffs_comp {A B C : ConstantDifferenceSystem q}
    (f : A ⟶ B) (g : B ⟶ C) :
    matrixOfLaurentCoeffs (f ≫ g).val =
      matrixOfLaurentCoeffs g.val * matrixOfLaurentCoeffs f.val :=
  matrixOfLaurentCoeffs_laurentMul g.val f.val

instance : Preadditive (ConstantDifferenceSystem q) where
  homGroup P Q := inferInstanceAs (AddCommGroup (Hom P Q))
  add_comp _ _ _ f g h := by exact hom_ext (laurentMul_add h.val f.val g.val)
  comp_add _ _ _ f g h := by exact hom_ext (add_laurentMul g.val h.val f.val)

@[simp] theorem zero_val (A B : ConstantDifferenceSystem q) : (0 : A ⟶ B).val = 0 := by
  exact Submodule.coe_zero

@[simp] theorem add_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f + g).val = f.val + g.val := by
  exact Submodule.coe_add f g

@[simp] theorem neg_val {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (-f).val = -f.val := by
  exact Submodule.coe_neg (horizontalLaurentSubmodule q A.matrix.val B.matrix.val) f

/-- Lift a constant intertwining matrix `X * A = B * X` to a degree-`0` morphism. -/
def ofConstantHom {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X) :
    A ⟶ B :=
  homMk (Finsupp.single 0 X) fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hX]
    · simp [hk]

@[simp] theorem ofConstantHom_val {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X) :
    (ofConstantHom X hX).val = Finsupp.single 0 X := (rfl)

theorem ofConstantHom_id (A : ConstantDifferenceSystem q) :
    ofConstantHom (1 : Matrix (Fin A.size) (Fin A.size) ℂ) (by simp) = 𝟙 A :=
  hom_ext rfl

theorem ofConstantHom_comp {A B C : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) ℂ) (hX : X * A.matrix.val = B.matrix.val * X)
    (Y : Matrix (Fin C.size) (Fin B.size) ℂ) (hY : Y * B.matrix.val = C.matrix.val * Y) :
    ofConstantHom X hX ≫ ofConstantHom Y hY =
      ofConstantHom (Y * X)
        (by rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]) := by
  apply hom_ext
  apply matrixOfLaurentCoeffs_injective
  rw [matrixOfLaurentCoeffs_comp]
  simp [ofConstantHom, matrixOfLaurentCoeffs_single, Matrix.map_mul]

/-- An equivalence of index sets reindexing `A` into `B` induces a degree-`0` isomorphism `A ≅ B`.
-/
def ofPermIso {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : B.matrix.val = A.matrix.val.reindex e e) : A ≅ B where
  hom := ofConstantHom (equivMatrix e) (by rw [h]; exact equivMatrix_intertwines e A.matrix.val)
  inv := ofConstantHom (equivMatrix e.symm) (by
    have h' : A.matrix.val = B.matrix.val.reindex e.symm e.symm := by
      rw [h]
      ext i j
      simp [Matrix.reindex_apply]
    rw [h']; exact equivMatrix_intertwines e.symm B.matrix.val)
  hom_inv_id := by
    rw [ofConstantHom_comp]
    refine (hom_ext ?_).trans (ofConstantHom_id A)
    simp [equivMatrix_symm_mul_equivMatrix]
  inv_hom_id := by
    rw [ofConstantHom_comp]
    refine (hom_ext ?_).trans (ofConstantHom_id B)
    simp [equivMatrix_mul_equivMatrix_symm]

/-- The underlying Laurent family of `(ofPermIso e h).hom` is concentrated in degree `0` with
coefficient `equivMatrix e`. -/
@[simp] theorem ofPermIso_hom_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h : B.matrix.val = A.matrix.val.reindex e e) :
    (ofPermIso e h).hom.val = Finsupp.single 0 (equivMatrix e) :=
  ofConstantHom_val _ (by rw [h]; exact equivMatrix_intertwines e A.matrix.val)

end Category

section ToRegularSingular

/-- Realize a morphism of constant systems as a morphism of the associated matrix difference
systems. -/
noncomputable def toMatrixSystemHom {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (f : A ⟶ B) :
    MatrixDifferenceSystem.ofConstant q A.matrix ⟶
      MatrixDifferenceSystem.ofConstant q B.matrix :=
  let H : Matrix (Fin (MatrixDifferenceSystem.ofConstant q B.matrix).size)
      (Fin (MatrixDifferenceSystem.ofConstant q A.matrix).size) (meromorphicGerms ℂ 0) :=
    (matrixOfLaurentCoeffs f.val : Matrix (Fin B.size) (Fin A.size) (meromorphicGerms ℂ 0))
  MatrixDifferenceSystem.homMk H <|
    (horizontal_iff_forall_meromorphicLaurentCoeff q A.matrix.val B.matrix.val
      (matrixOfLaurentCoeffs f.val)).mpr fun k ↦ by
        rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
        exact (mem_horizontalLaurentSubmodule q A.matrix.val B.matrix.val f.val).mp f.property k

private theorem toMatrixSystemHom_val {q : ℂˣ} {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (toMatrixSystemHom f).val = matrixOfLaurentCoeffs f.val := by
  dsimp only [toMatrixSystemHom]
  exact MatrixDifferenceSystem.homMk_val _ _

/-- Realize a constant `q`-difference system as a regular singular `q`-difference module. -/
@[expose] def toRegularSingular (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ (isRegularSingular q).FullSubcategory where
  obj A := ⟨(MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule,
    isRegularSingular_iff.mpr (MatrixDifferenceSystem.isRegularSingular_ofConstant q A.matrix)⟩
  map {A B} f :=
    ObjectProperty.homMk ((MatrixDifferenceSystem.realization _).map (toMatrixSystemHom f))
  map_id A := by
    apply ObjectProperty.hom_ext
    have hid : matrixOfLaurentCoeffs (𝟙 A : A ⟶ A).val = 1 := by
      simp [matrixOfLaurentCoeffs_single, Matrix.map_one _ (map_zero _) (map_one _)]
    have h : toMatrixSystemHom (𝟙 A : A ⟶ A) = 𝟙 _ := by
      apply MatrixDifferenceSystem.hom_ext
      have h1 : (toMatrixSystemHom (𝟙 A : A ⟶ A)).val =
          (matrixOfLaurentCoeffs (𝟙 A : A ⟶ A).val : Matrix (Fin A.size) (Fin A.size) _) :=
        toMatrixSystemHom_val (𝟙 A)
      have h2 : Subtype.val (𝟙 (MatrixDifferenceSystem.ofConstant q A.matrix)) =
          (1 : Matrix (Fin A.size) (Fin A.size) _) :=
        MatrixDifferenceSystem.id_val _
      exact h1.trans (hid.trans h2.symm)
    exact (congrArg (MatrixDifferenceSystem.realization _).map h).trans
      ((MatrixDifferenceSystem.realization _).map_id _)
  map_comp {A B C} f g := by
    apply ObjectProperty.hom_ext
    have hcomp : toMatrixSystemHom (f ≫ g) = toMatrixSystemHom f ≫ toMatrixSystemHom g := by
      apply MatrixDifferenceSystem.hom_ext
      let φf : Matrix (Fin B.size) (Fin A.size) (meromorphicGerms ℂ 0) :=
        (toMatrixSystemHom f).val
      let φg : Matrix (Fin C.size) (Fin B.size) (meromorphicGerms ℂ 0) :=
        (toMatrixSystemHom g).val
      have hf : φf = matrixOfLaurentCoeffs f.val := toMatrixSystemHom_val f
      have hg : φg = matrixOfLaurentCoeffs g.val := toMatrixSystemHom_val g
      have h1 : (toMatrixSystemHom (f ≫ g)).val =
          (matrixOfLaurentCoeffs (f ≫ g).val : Matrix (Fin C.size) (Fin A.size) _) :=
        toMatrixSystemHom_val (f ≫ g)
      have hmul : φg * φf = matrixOfLaurentCoeffs g.val * matrixOfLaurentCoeffs f.val :=
        congrArg₂ HMul.hMul hg hf
      have hcv : (toMatrixSystemHom f ≫ toMatrixSystemHom g).val = (φg * φf :
          Matrix (Fin C.size) (Fin A.size) _) :=
        MatrixDifferenceSystem.comp_val (toMatrixSystemHom f) (toMatrixSystemHom g)
      exact h1.trans ((matrixOfLaurentCoeffs_comp f g).trans (hmul.symm.trans hcv.symm))
    exact (congrArg (MatrixDifferenceSystem.realization _).map hcomp).trans
      ((MatrixDifferenceSystem.realization _).map_comp _ _)

/-- Evaluating the realization of a morphism `u : A ⟶ B` on a vector `v` gives multiplication by
`matrixOfLaurentCoeffs u.val`. -/
theorem toRegularSingular_map_apply {q : ℂˣ} {A B : ConstantDifferenceSystem q}
    (u : A ⟶ B) (v : Fin A.size → meromorphicGerms ℂ 0) (i : Fin B.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom v : Fin B.size → meromorphicGerms ℂ 0) i =
      ((matrixOfLaurentCoeffs u.val).mulVec v) i := by
  have h1 : (((toRegularSingular q).map u).hom.hom.f.hom v : Fin B.size → meromorphicGerms ℂ 0) i =
      ((toMatrixSystemHom u).val.mulVec v) i := by
    change ((MatrixDifferenceSystem.realization _).map (toMatrixSystemHom u)).hom.f.hom v i = _
    rw [MatrixDifferenceSystem.realization_map_hom_f_hom]
    rfl
  rw [h1]
  have hv : (toMatrixSystemHom u).val = matrixOfLaurentCoeffs u.val := toMatrixSystemHom_val u
  exact congrFun (congrArg (fun M : Matrix (Fin B.size) (Fin A.size) (meromorphicGerms ℂ 0) ↦
    M.mulVec v) hv) i

instance (q : ℂˣ) : (toRegularSingular q).Additive where
  map_add {A B f g} := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    let v' : Fin A.size → meromorphicGerms ℂ 0 := v
    let i' : Fin B.size := i
    have hv : matrixOfLaurentCoeffs (f + g).val =
        matrixOfLaurentCoeffs f.val + matrixOfLaurentCoeffs g.val :=
      map_add _ _ _
    change (((toRegularSingular q).map (f + g)).hom.hom.f.hom v' :
        Fin B.size → meromorphicGerms ℂ 0) i' =
      (((toRegularSingular q).map f).hom.hom.f.hom v' :
          Fin B.size → meromorphicGerms ℂ 0) i' +
        (((toRegularSingular q).map g).hom.hom.f.hom v' :
          Fin B.size → meromorphicGerms ℂ 0) i'
    rw [toRegularSingular_map_apply (f + g) v' i', toRegularSingular_map_apply f v' i',
      toRegularSingular_map_apply g v' i', hv, Matrix.add_mulVec, Pi.add_apply]

instance (q : ℂˣ) : (toRegularSingular q).Faithful where
  map_injective {A B f g} h := by
    apply hom_ext
    apply matrixOfLaurentCoeffs_injective
    have h' := congrArg (fun x ↦ x.hom) h
    have h'' := (MatrixDifferenceSystem.realization
      (meromorphicGerms.rescale q).toRingEquiv.toRingHom).map_injective h'
    exact (toMatrixSystemHom_val f).symm.trans ((congrArg Subtype.val h'').trans
      (toMatrixSystemHom_val g))

/-- For an infinite-order dilation `q`, `toRegularSingular q` is full. -/
theorem full_toRegularSingular {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (toRegularSingular q).Full where
  map_surjective {A B} f := by
    let R := MatrixDifferenceSystem.realization
      (meromorphicGerms.rescale q).toRingEquiv.toRingHom
    let g := R.preimage f.hom
    have hg : R.map g = f.hom := R.map_preimage f.hom
    let H : horizontalSubmodule q A.matrix.val B.matrix.val :=
      ⟨g.val, (mem_horizontalSubmodule q A.matrix.val B.matrix.val g.val).mpr g.property⟩
    let F := (horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val) H
    refine ⟨F, ?_⟩
    apply ObjectProperty.hom_ext
    have hmat : matrixOfLaurentCoeffs F.val = g.val := by
      rw [← horizontalLaurentEquiv_symm_val q hq A.matrix.val A.matrix.isUnit B.matrix.val F]
      exact congrArg Subtype.val
        ((horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val).left_inv H)
    have hsys : toMatrixSystemHom F = g :=
      MatrixDifferenceSystem.hom_ext ((toMatrixSystemHom_val F).trans hmat)
    exact (congrArg R.map hsys).trans hg

private theorem not_isOfFinOrder_of_norm_lt_one {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    ¬ IsOfFinOrder q := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hqn⟩
  have hnorm : ‖(q : ℂ)‖ ^ n = 1 := by
    simp only [← norm_pow, ← Units.val_pow_eq_pow_val, hqn, Units.val_one, norm_one]
  exact ne_of_lt (pow_lt_one₀ (norm_nonneg _) hq hn.ne') hnorm

/-- For `‖q‖ < 1`, `toRegularSingular q` is essentially surjective. -/
theorem essSurj_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).EssSurj where
  mem_essImage M := by
    obtain ⟨n, C, -, ⟨e⟩⟩ := FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular hq
      (isRegularSingular_iff.mp M.property)
    exact ⟨⟨n, C⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

end ToRegularSingular

section Equivalence

/-- For `‖q‖ < 1`, realization of constant `q`-difference systems is an equivalence with regular
singular `q`-difference modules. -/
theorem isEquivalence_toRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).IsEquivalence :=
  @Functor.IsEquivalence.mk _ _ _ _ (toRegularSingular q)
    inferInstance (full_toRegularSingular (not_isOfFinOrder_of_norm_lt_one hq))
    (essSurj_toRegularSingular hq)

/-- The equivalence between constant `q`-difference systems and regular singular `q`-difference
modules when `‖q‖ < 1`. -/
@[expose] def equivalence {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    ConstantDifferenceSystem q ≌ (isRegularSingular q).FullSubcategory :=
  letI := isEquivalence_toRegularSingular hq
  (toRegularSingular q).asEquivalence

/-- The abelian category structure on `ConstantDifferenceSystem q` transferred from regular
singular `q`-difference modules when `‖q‖ < 1`. -/
@[expose, instance_reducible]
def abelian {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) : Abelian (ConstantDifferenceSystem q) :=
  letI := isEquivalence_toRegularSingular hq
  letI : HasFiniteProducts (ConstantDifferenceSystem q) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toRegularSingular q)⟩
  abelianOfEquivalence (toRegularSingular q)

/-- A short complex of constant `q`-difference systems is short exact precisely when its image in
regular singular `q`-difference modules is short exact. -/
theorem shortExact_map_toRegularSingular_iff {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelian hq
    (S.map (toRegularSingular q)).ShortExact ↔ S.ShortExact :=
  letI := abelian hq
  letI := isEquivalence_toRegularSingular hq
  ShortExact.shortExact_map_iff (toRegularSingular q)

/-- A short complex of regular singular `q`-difference modules is short exact precisely when its
image under the quasi-inverse to constant systems is short exact. -/
theorem shortExact_map_equivalence_inverse_iff {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (isRegularSingular q).FullSubcategory) :
    letI := abelian hq
    (S.map (equivalence hq).inverse).ShortExact ↔ S.ShortExact :=
  letI := abelian hq
  letI := isEquivalence_toRegularSingular hq
  ShortExact.shortExact_map_iff (equivalence hq).inverse

end Equivalence

end ConstantDifferenceSystem

end TauCeti
