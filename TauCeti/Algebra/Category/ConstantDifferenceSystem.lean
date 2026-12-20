/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.HorizontalLaurent
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Reindex

/-!
# The category of constant q-difference systems with Laurent morphisms

For a commutative ring `K` and a unit `q : Kˣ`, `TauCeti.ConstantDifferenceSystem q` has
invertible finite square matrices `C ∈ GLₙ(K)` (including `n = 0`) as objects, and finitely
supported Laurent families `F : ℤ →₀ Matrix (Fin m) (Fin n) K` satisfying
`q ^ k • (F k * A) = B * F k` in every degree `k` as morphisms. Composition is Laurent matrix
convolution `Finsupp.laurentMatrixMul`.

This category is `K`-linear and carries a symmetric monoidal structure given by the flattened
Kronecker product (`Matrix.GeneralLinearGroup.kronecker` reindexed by `finProdFinEquiv`) with unit
the `1 × 1` identity matrix, and the tensor product is `K`-bilinear.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  Lemma 2.1.3.2 and §2.1.
-/

public section

noncomputable section

open CategoryTheory Matrix MonoidalCategory
open scoped Kronecker

universe u

namespace TauCeti

/-- A constant `q`-difference system `σ_q Y = C Y` of finite size over a commutative ring `K`. -/
@[ext] structure ConstantDifferenceSystem {K : Type u} [CommSemiring K] (q : Kˣ) where
  /-- The size of the system. -/
  size : ℕ
  /-- The invertible constant coefficient matrix. -/
  matrix : GL (Fin size) K

namespace ConstantDifferenceSystem


open Finsupp Equiv

section Category

variable {K : Type u} [CommSemiring K] {q : Kˣ}

/-- The `K`-submodule of finitely supported Laurent intertwiners from `A` to `B`. -/
abbrev homSubmodule (A B : ConstantDifferenceSystem q) :=
  horizontalLaurentSubmodule q A.matrix.val B.matrix.val

/-- Laurent polynomial intertwiners from `A` to `B`. -/
abbrev Hom (A B : ConstantDifferenceSystem q) :=
  ↥(homSubmodule A B)

instance : Category (ConstantDifferenceSystem q) where
  Hom := Hom
  id A := ⟨Finsupp.single 0 1, (mem_horizontalLaurentSubmodule q _ _ _).mpr fun k ↦ by
    by_cases hk : k = 0 <;> simp [hk]⟩
  comp f g := ⟨g.val.laurentMatrixMul f.val,
    laurentMatrixMul_mem_horizontalLaurentSubmodule f.property g.property⟩
  id_comp _ := Subtype.ext (Finsupp.laurentMatrixMul_single_zero_one _)
  comp_id _ := Subtype.ext (Finsupp.single_zero_one_laurentMatrixMul _)
  assoc _ _ _ := Subtype.ext (Finsupp.laurentMatrixMul_assoc _ _ _).symm

/-- Construct a morphism from a finitely supported family satisfying the intertwining law. -/
def homMk {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) K)
    (h : ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A.matrix.val) = B.matrix.val * F k) : A ⟶ B :=
  ⟨F, (mem_horizontalLaurentSubmodule q _ _ F).mpr h⟩

@[simp] theorem homMk_val {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) K) (h) :
    (homMk (A := A) (B := B) F h).val = F := (rfl)

/-- Two morphisms agree if their underlying Laurent coefficient families agree. -/
@[ext] theorem hom_ext {A B : ConstantDifferenceSystem q} {f g : A ⟶ B}
    (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (A : ConstantDifferenceSystem q) :
    (𝟙 A : A ⟶ A).val = Finsupp.single 0 1 := (rfl)

@[simp] theorem comp_val {A B C : ConstantDifferenceSystem q} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = g.val.laurentMatrixMul f.val := (rfl)

/-- A constant matrix intertwining `A` and `B` yields a degree-zero morphism. -/
def ofConstHom {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K)
    (hX : X * A.matrix.val = B.matrix.val * X) : A ⟶ B :=
  homMk (Finsupp.single 0 X) fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simpa using hX
    · simp [hk]

@[simp] theorem ofConstHom_val {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K) (hX) :
    (ofConstHom (A := A) (B := B) X hX).val = Finsupp.single 0 X := (rfl)

@[simp] theorem ofConstHom_one (A : ConstantDifferenceSystem q) :
    ofConstHom (A := A) (B := A) 1 (by simp) = 𝟙 A := by
  ext; simp

@[simp] theorem ofConstHom_comp {A B C : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K) (hX)
    (Y : Matrix (Fin C.size) (Fin B.size) K) (hY) :
    ofConstHom X hX ≫ ofConstHom Y hY =
      ofConstHom (Y * X) (by rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]) :=
  by ext; simp

private theorem reindex_toPEquiv_toMatrix_intertwines {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) K) :
    e.symm.toPEquiv.toMatrix * M = Matrix.reindex e e M * e.symm.toPEquiv.toMatrix := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.reindex_apply, Matrix.submatrix_submatrix]

/-- Reindexing a system along an equivalence of index sets gives an isomorphism. -/
def reindexIso {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : B.matrix = Units.map (Matrix.reindexRingEquiv K e).toMonoidHom A.matrix) : A ≅ B where
  hom := ofConstHom e.symm.toPEquiv.toMatrix (by
    rw [h, Units.coe_map, RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom,
      Matrix.coe_reindexRingEquiv]
    exact reindex_toPEquiv_toMatrix_intertwines e A.matrix.val)
  inv := ofConstHom e.toPEquiv.toMatrix (by
    rw [h, Units.coe_map, RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom,
      Matrix.coe_reindexRingEquiv]
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
      reindex_toPEquiv_toMatrix_intertwines e.symm (Matrix.reindex e e A.matrix.val))
  hom_inv_id := by
    rw [ofConstHom_comp]
    exact hom_ext (by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans])
  inv_hom_id := by
    rw [ofConstHom_comp]
    exact hom_ext (by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans])

@[simp] theorem reindexIso_hom_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h) :
    (reindexIso (A := A) (B := B) e h).hom.val = laurentReindexMatrix e :=
  by rw [laurentReindexMatrix_eq_single]; rfl

@[simp] theorem reindexIso_inv_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h) :
    (reindexIso (A := A) (B := B) e h).inv.val = laurentReindexMatrix e.symm :=
  by rw [laurentReindexMatrix_eq_single]; rfl

private theorem reindexIso_naturality {A B A' B' : ConstantDifferenceSystem q}
    (eA : Fin A.size ≃ Fin A'.size) (eB : Fin B.size ≃ Fin B'.size)
    (hA : A'.matrix = Units.map (Matrix.reindexRingEquiv K eA).toMonoidHom A.matrix)
    (hB : B'.matrix = Units.map (Matrix.reindexRingEquiv K eB).toMonoidHom B.matrix)
    (f : A ⟶ B) (g : A' ⟶ B')
    (h : f.val.mapRange (Matrix.reindex eB eA) (by rfl) = g.val) :
    f ≫ (reindexIso eB hB).hom = (reindexIso eA hA).hom ≫ g := by
  apply hom_ext
  simp only [comp_val, reindexIso_hom_val]
  exact (laurentReindexMatrix_laurentMatrixMul eA eB f.val).trans
    (congrArg (fun F ↦ F.laurentMatrixMul (laurentReindexMatrix eA)) h)

/-- The morphism eqToHom is the degree-zero identity reindexed along the equality of sizes. -/
theorem eqToHom_val {A B : ConstantDifferenceSystem q} (h : A = B) :
    (eqToHom h).val = laurentReindexMatrix (finCongr (congrArg size h)) := by
  subst h
  simp [laurentReindexMatrix_eq_single]

end Category

section Monoidal

variable {K : Type u} [CommSemiring K] {q : Kˣ}

/-- The tensor product of two constant systems, using the flattened Kronecker product. -/
abbrev tensorObj (A B : ConstantDifferenceSystem q) : ConstantDifferenceSystem q :=
  ⟨A.size * B.size, Units.map (Matrix.reindexRingEquiv K finProdFinEquiv).toMonoidHom
    (A.matrix.kronecker B.matrix)⟩

/-- The unit constant system of size `1`. -/
abbrev tensorUnit (q : Kˣ) : ConstantDifferenceSystem q := ⟨1, 1⟩

/-- The tensor product of two Laurent morphisms. -/
def tensorHom {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    tensorObj A₁ A₂ ⟶ tensorObj B₁ B₂ :=
  ⟨(f.val.laurentKronecker g.val).laurentFlatten,
    by
      rw [laurentFlatten_eq_mapRange]
      exact mapRange_reindex_mem_horizontalLaurentSubmodule finProdFinEquiv finProdFinEquiv
        (laurentKronecker_mem_horizontalLaurentSubmodule f.property g.property)⟩

private theorem tensorHom_comp_eq {A₁ B₁ C₁ A₂ B₂ C₂ : ConstantDifferenceSystem q}
    (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ C₁) (g₁ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) :
    tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ = tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  hom_ext (laurentFlatten_laurentMatrixMul_laurentKronecker_laurentMatrixMul
    f₁.val f₂.val g₁.val g₂.val).symm

instance : MonoidalCategoryStruct (ConstantDifferenceSystem q) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit q
  associator A B C := reindexIso (finCongr (Nat.mul_assoc A.size B.size C.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_assoc A.matrix.val B.matrix.val _))
  leftUnitor A := reindexIso (finCongr (Nat.one_mul A.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_one_kronecker A.matrix.val).symm)
  rightUnitor A := reindexIso (finCongr (Nat.mul_one A.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_one A.matrix.val).symm)

@[simp] theorem tensorObj_size (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).size = A.size * B.size := (rfl)
@[simp] theorem tensorObj_matrix (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).matrix = Units.map (Matrix.reindexRingEquiv K finProdFinEquiv).toMonoidHom
    (A.matrix.kronecker B.matrix) :=
  (rfl)
@[simp] theorem tensorUnit_size : (𝟙_ (ConstantDifferenceSystem q)).size = 1 := (rfl)
@[simp] theorem tensorUnit_matrix : (𝟙_ (ConstantDifferenceSystem q)).matrix = 1 := (rfl)
@[simp] theorem tensorHom_val {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g).val = (f.val.laurentKronecker g.val).laurentFlatten := (rfl)

@[simp] theorem whiskerLeft_val (X : ConstantDifferenceSystem q)
    {Y Z : ConstantDifferenceSystem q} (g : Y ⟶ Z) :
    (X ◁ g).val = ((Finsupp.single 0 1).laurentKronecker g.val).laurentFlatten := (rfl)

@[simp] theorem whiskerRight_val {Y Z : ConstantDifferenceSystem q}
    (g : Y ⟶ Z) (X : ConstantDifferenceSystem q) :
    (g ▷ X).val = (g.val.laurentKronecker (Finsupp.single 0 1)).laurentFlatten := (rfl)

@[simp] theorem associator_hom_val (A B C : ConstantDifferenceSystem q) :
    (α_ A B C).hom.val = laurentReindexMatrix (finCongr (Nat.mul_assoc A.size B.size C.size)) :=
  by rw [laurentReindexMatrix_eq_single]; rfl
@[simp] theorem leftUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (λ_ A).hom.val = laurentReindexMatrix (finCongr (Nat.one_mul A.size)) :=
  by rw [laurentReindexMatrix_eq_single]; rfl
@[simp] theorem rightUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (ρ_ A).hom.val = laurentReindexMatrix (finCongr (Nat.mul_one A.size)) :=
  by rw [laurentReindexMatrix_eq_single]; rfl

@[simp] theorem associator_inv_val (A B C : ConstantDifferenceSystem q) :
    (α_ A B C).inv.val =
      laurentReindexMatrix (finCongr (Nat.mul_assoc A.size B.size C.size)).symm :=
  by rw [laurentReindexMatrix_eq_single]; rfl
@[simp] theorem leftUnitor_inv_val (A : ConstantDifferenceSystem q) :
    (λ_ A).inv.val = laurentReindexMatrix (finCongr (Nat.one_mul A.size)).symm :=
  by rw [laurentReindexMatrix_eq_single]; rfl
@[simp] theorem rightUnitor_inv_val (A : ConstantDifferenceSystem q) :
    (ρ_ A).inv.val = laurentReindexMatrix (finCongr (Nat.mul_one A.size)).symm :=
  by rw [laurentReindexMatrix_eq_single]; rfl

private theorem tensorHom_id_id (A B : ConstantDifferenceSystem q) :
    tensorHom (𝟙 A) (𝟙 B) = 𝟙 (tensorObj A B) :=
  hom_ext (laurentFlatten_single_one_laurentKronecker_single_one A.size B.size)

private theorem comp_perm_congr {a b c d : ℕ}
    {F F' : ℤ →₀ Matrix (Fin d) (Fin c) K} {G G' : ℤ →₀ Matrix (Fin b) (Fin a) K}
    (e : Fin b ≃ Fin c) (hF : F = F') (hG : G = G') :
    (F.laurentMatrixMul (laurentReindexMatrix e)).laurentMatrixMul G =
      (F'.laurentMatrixMul (laurentReindexMatrix e)).laurentMatrixMul G' := by
  rw [hF, hG]

private theorem laurentReindexMatrix_triangle (a b : ℕ) :
    (laurentReindexMatrix (K := K)
      (finProdFinCongr (Equiv.refl (Fin a)) (finCongr (Nat.one_mul b)))).laurentMatrixMul
      (laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc a 1 b))) =
      laurentReindexMatrix (finProdFinCongr (finCongr (Nat.mul_one a)) (Equiv.refl (Fin b))) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_triangle a b)

private theorem laurentReindexMatrix_pentagon (w x y z : ℕ) :
    let a1 : Fin (w * x * y * z) ≃ Fin (w * (x * y) * z) :=
      finProdFinCongr (finCongr (Nat.mul_assoc w x y)) (Equiv.refl (Fin z))
    let a2 : Fin (w * (x * y) * z) ≃ Fin (w * (x * y * z)) :=
      finCongr (Nat.mul_assoc w (x * y) z)
    let a3 : Fin (w * (x * y * z)) ≃ Fin (w * (x * (y * z))) :=
      finProdFinCongr (Equiv.refl (Fin w)) (finCongr (Nat.mul_assoc x y z))
    ((laurentReindexMatrix (K := K) a3).laurentMatrixMul
      (laurentReindexMatrix a2)).laurentMatrixMul (laurentReindexMatrix a1) =
      (laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc w x (y * z)))).laurentMatrixMul
        (laurentReindexMatrix (finCongr (Nat.mul_assoc (w * x) y z))) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_pentagon w x y z)

private theorem laurentReindexMatrix_hexagon_forward (x y z : ℕ) :
    let b1 : Fin (x * y * z) ≃ Fin (y * x * z) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * y) ≃ Fin (y * x)) (Equiv.refl (Fin z))
    let b2 : Fin (y * (x * z)) ≃ Fin (y * (z * x)) :=
      finProdFinCongr (Equiv.refl (Fin y)) (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x))
    ((laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc y z x))).laurentMatrixMul
        (laurentReindexMatrix
          (finMulCommEquiv : Fin (x * (y * z)) ≃ Fin (y * z * x)))).laurentMatrixMul
      (laurentReindexMatrix (finCongr (Nat.mul_assoc x y z))) =
      ((laurentReindexMatrix (K := K) b2).laurentMatrixMul
          (laurentReindexMatrix (finCongr (Nat.mul_assoc y x z)))).laurentMatrixMul
        (laurentReindexMatrix b1) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_hexagon_forward x y z)

private theorem laurentReindexMatrix_hexagon_reverse (x y z : ℕ) :
    let c1 : Fin (x * (y * z)) ≃ Fin (x * (z * y)) :=
      finProdFinCongr (Equiv.refl (Fin x)) (finMulCommEquiv : Fin (y * z) ≃ Fin (z * y))
    let c2 : Fin (x * z * y) ≃ Fin (z * x * y) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x)) (Equiv.refl (Fin y))
    ((laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc z x y)).symm).laurentMatrixMul
        (laurentReindexMatrix
          (finMulCommEquiv : Fin (x * y * z) ≃ Fin (z * (x * y))))).laurentMatrixMul
      (laurentReindexMatrix (finCongr (Nat.mul_assoc x y z)).symm) =
      ((laurentReindexMatrix (K := K) c2).laurentMatrixMul
          (laurentReindexMatrix (finCongr (Nat.mul_assoc x z y)).symm)).laurentMatrixMul
        (laurentReindexMatrix c1) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_hexagon_reverse x y z)

instance : MonoidalCategory (ConstantDifferenceSystem q) :=
  MonoidalCategory.ofTensorHom (by exact tensorHom_id_id) (by intros; rfl) (by intros; rfl)
    (by exact fun f g h i ↦ tensorHom_comp_eq f h g i)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      exact reindexIso_naturality (finCongr (Nat.mul_assoc _ _ _)) (finCongr (Nat.mul_assoc _ _ _))
        _ _ _ _ (mapRange_reindex_laurentFlatten_laurentKronecker_assoc f₁.val f₂.val f₃.val))
    (leftUnitor_naturality := fun f ↦ by
      exact reindexIso_naturality (finCongr (Nat.one_mul _)) (finCongr (Nat.one_mul _))
        _ _ _ _ (mapRange_reindex_laurentFlatten_single_one_laurentKronecker f.val))
    (rightUnitor_naturality := fun f ↦ by
      exact reindexIso_naturality (finCongr (Nat.mul_one _)) (finCongr (Nat.mul_one _))
        _ _ _ _ (mapRange_reindex_laurentFlatten_laurentKronecker_single_one f.val))
    (triangle := fun A B ↦ by
      apply hom_ext
      simp only [comp_val, tensorHom_val, id_val, associator_hom_val,
        leftUnitor_hom_val, rightUnitor_hom_val]
      have hL := laurentFlatten_single_one_laurentKronecker_laurentReindexMatrix (K := K)
        A.size (finCongr (Nat.one_mul B.size))
      have hR := laurentFlatten_laurentReindexMatrix_laurentKronecker_single_one (K := K)
        (finCongr (Nat.mul_one A.size)) B.size
      exact (congrArg (fun F ↦ F.laurentMatrixMul
        (laurentReindexMatrix (finCongr (Nat.mul_assoc A.size 1 B.size)))) hL).trans
        ((laurentReindexMatrix_triangle A.size B.size).trans hR.symm))
    (pentagon := fun W X Y Z ↦ by
      apply hom_ext
      simp only [comp_val, tensorHom_val, id_val, associator_hom_val]
      exact (comp_perm_congr (finCongr (Nat.mul_assoc W.size (X.size * Y.size) Z.size))
        (laurentFlatten_single_one_laurentKronecker_laurentReindexMatrix
          W.size (finCongr (Nat.mul_assoc X.size Y.size Z.size)))
        (laurentFlatten_laurentReindexMatrix_laurentKronecker_single_one
          (finCongr (Nat.mul_assoc W.size X.size Y.size)) Z.size)).trans
        (laurentReindexMatrix_pentagon (K := K) W.size X.size Y.size Z.size))

instance : BraidedCategory (ConstantDifferenceSystem q) where
  braiding A B := reindexIso finMulCommEquiv
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_comm A.matrix.val B.matrix.val).symm)
  braiding_naturality_right X {Y Z} f := by
    refine reindexIso_naturality (finMulCommEquiv (m := X.size) (n := Y.size))
      (finMulCommEquiv (m := X.size) (n := Z.size)) _ _ (X ◁ f) (f ▷ X) ?_
    simpa only [whiskerLeft_val, whiskerRight_val, id_val] using
      mapRange_reindex_laurentFlatten_laurentKronecker_comm (Subtype.val (𝟙 X)) f.val
  braiding_naturality_left {X Z} f Y := by
    refine reindexIso_naturality (finMulCommEquiv (m := X.size) (n := Y.size))
      (finMulCommEquiv (m := Z.size) (n := Y.size)) _ _ (f ▷ Y) (Y ◁ f) ?_
    simpa only [whiskerLeft_val, whiskerRight_val, id_val] using
      mapRange_reindex_laurentFlatten_laurentKronecker_comm f.val (Subtype.val (𝟙 Y))
  hexagon_forward X Y Z := by
    apply hom_ext
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_hom_val,
      reindexIso_hom_val]
    exact (laurentReindexMatrix_hexagon_forward X.size Y.size Z.size).trans
      (comp_perm_congr (finCongr (Nat.mul_assoc Y.size X.size Z.size))
        (laurentFlatten_single_one_laurentKronecker_laurentReindexMatrix
          Y.size (finMulCommEquiv (m := X.size) (n := Z.size)))
        (laurentFlatten_laurentReindexMatrix_laurentKronecker_single_one
          (finMulCommEquiv (m := X.size) (n := Y.size)) Z.size)).symm
  hexagon_reverse X Y Z := by
    apply hom_ext
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_inv_val,
      reindexIso_hom_val]
    exact (laurentReindexMatrix_hexagon_reverse X.size Y.size Z.size).trans
      (comp_perm_congr (finCongr (Nat.mul_assoc X.size Z.size Y.size)).symm
        (laurentFlatten_laurentReindexMatrix_laurentKronecker_single_one
          (finMulCommEquiv (m := X.size) (n := Z.size)) Y.size)
        (laurentFlatten_single_one_laurentKronecker_laurentReindexMatrix
          X.size (finMulCommEquiv (m := Y.size) (n := Z.size)))).symm

@[simp] theorem braiding_hom_val (A B : ConstantDifferenceSystem q) :
    (β_ A B).hom.val = laurentReindexMatrix (finMulCommEquiv : Fin (A.size * B.size) ≃ _) :=
  by rw [laurentReindexMatrix_eq_single]; rfl

@[simp] theorem braiding_inv_val (A B : ConstantDifferenceSystem q) :
    (β_ A B).inv.val = laurentReindexMatrix (finMulCommEquiv : Fin (A.size * B.size) ≃ _).symm :=
  by rw [laurentReindexMatrix_eq_single]; rfl

instance : SymmetricCategory (ConstantDifferenceSystem q) where
  symmetry A B := by
    apply (Iso.hom_comp_eq_id (β_ A B)).mpr
    apply hom_ext
    rw [braiding_hom_val, braiding_inv_val, TauCeti.finMulCommEquiv_symm]

end Monoidal

section Additive

variable {K : Type u} [CommRing K] {q : Kˣ}

instance : Preadditive (ConstantDifferenceSystem q) where
  homGroup A B := (homSubmodule A B).addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext (Finsupp.laurentMatrixMul_add _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Finsupp.add_laurentMatrixMul _ _ _)

instance : Linear K (ConstantDifferenceSystem q) where
  homModule A B := (homSubmodule A B).module
  smul_comp _ _ _ _ _ _ := hom_ext (Finsupp.laurentMatrixMul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Finsupp.smul_laurentMatrixMul _ _ _)

@[simp] theorem zero_val {A B : ConstantDifferenceSystem q} : (0 : A ⟶ B).val = 0 := (rfl)
@[simp] theorem add_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f + g).val = f.val + g.val := (rfl)
@[simp] theorem neg_val {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (-f).val = -f.val := (rfl)
@[simp] theorem sub_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f - g).val = f.val - g.val := (rfl)
@[simp] theorem smul_val {A B : ConstantDifferenceSystem q} (c : K) (f : A ⟶ B) :
    (c • f).val = c • f.val := (rfl)

instance : MonoidalPreadditive (ConstantDifferenceSystem q) where
  whiskerLeft_zero := by intros; apply hom_ext; simp
  zero_whiskerRight := by intros; apply hom_ext; simp
  whiskerLeft_add := by
    intros; apply hom_ext
    simp [Finsupp.laurentKronecker_add]
  add_whiskerRight := by
    intros; apply hom_ext
    simp [Finsupp.add_laurentKronecker]

instance : MonoidalLinear K (ConstantDifferenceSystem q) where
  whiskerLeft_smul := by
    intros; apply hom_ext
    rw [whiskerLeft_val, smul_val, Finsupp.laurentKronecker_smul, smul_val, whiskerLeft_val]
    exact laurentFlatten_smul _ _
  smul_whiskerRight := by
    intros; apply hom_ext
    rw [whiskerRight_val, smul_val, Finsupp.smul_laurentKronecker, smul_val, whiskerRight_val]
    exact laurentFlatten_smul _ _

end Additive

end ConstantDifferenceSystem

end TauCeti
