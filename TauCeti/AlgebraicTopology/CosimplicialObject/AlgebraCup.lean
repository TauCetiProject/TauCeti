/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.AlgebraicTopology.CosimplicialObject.Cup

/-!
# The product on the cohomology of a cosimplicial commutative algebra

The multiplication of each algebra gives a cup pairing of the underlying cosimplicial
modules. Its Alexander–Whitney product is associative, unital and graded commutative on
cohomology. The construction applies in particular to Čech complexes of ring presheaves.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped TensorProduct Simplicial

universe u

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [CommRing A] (B : CosimplicialObject (CommAlgCat.{u} A))

/-- The underlying cosimplicial module of a cosimplicial commutative algebra. -/
abbrev modules : CosimplicialObject (ModuleCat.{u} A) :=
  B ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A)

/-- The alternating complex of a cosimplicial commutative algebra. -/
abbrev algebraComplex := (alternatingCofaceMapComplex _).obj B.modules

/-- The cup pairing induced by the multiplication of the terms. -/
@[expose] def mulPairing : CupPairing B.modules B.modules B.modules :=
  CupPairing.mk' (fun n ↦ ModuleCat.ofHom (LinearMap.mul' A (B.obj n))) fun m _ α ↦ by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
    change B.obj m at x y
    erw [LinearMap.mul'_apply, LinearMap.mul'_apply]
    exact (map_mul (B.map α).hom x y).symm

theorem mulPairing_tmul (n : SimplexCategory) (x y : B.obj n) :
    (B.mulPairing.μ n).hom (x ⊗ₜ[A] y) = x * y := by
  rw [mulPairing, CupPairing.mk'_μ]
  erw [LinearMap.mul'_apply]

theorem mulPairing_assoc (n : SimplexCategory) :
    (B.mulPairing.μ n ▷ B.modules.obj n) ≫ B.mulPairing.μ n =
      (α_ _ _ _).hom ≫ (B.modules.obj n ◁ B.mulPairing.μ n) ≫ B.mulPairing.μ n := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.associator_hom_apply]
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change B.obj n at x y z
  erw [mulPairing_tmul, mulPairing_tmul, mulPairing_tmul, mulPairing_tmul]
  exact mul_assoc x y z

theorem mulPairing_comm (n : SimplexCategory) :
    (β_ (B.modules.obj n) (B.modules.obj n)).hom ≫ B.mulPairing.μ n = B.mulPairing.μ n := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply]
  change B.obj n at x y
  erw [mulPairing_tmul, mulPairing_tmul]
  exact mul_comm y x

/-- The cup product on cohomology. -/
@[expose] def cupProduct (i j n : ℕ) (h : i + j = n) :
    B.algebraComplex.homology i →ₗ[A] B.algebraComplex.homology j →ₗ[A]
      B.algebraComplex.homology n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ B.mulPairing.cupBilin
    B.mulPairing.d_cupBilin i j n h

theorem cupProduct_assoc {i j k m l n : ℕ} (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : j + k = l) (h₄ : i + l = n) (x : B.algebraComplex.homology i)
    (y : B.algebraComplex.homology j) (z : B.algebraComplex.homology k) :
    B.cupProduct m k n h₂ (B.cupProduct i j m h₁ x y) z =
      B.cupProduct i l n h₄ x (B.cupProduct j k l h₃ y z) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc
    B.mulPairing.cupBilin B.mulPairing.d_cupBilin B.mulPairing.cupBilin B.mulPairing.d_cupBilin
    B.mulPairing.cupBilin B.mulPairing.d_cupBilin B.mulPairing.cupBilin B.mulPairing.d_cupBilin
    h₁ h₂ h₃ h₄ (B.mulPairing.cupBilin_assoc B.mulPairing B.mulPairing B.mulPairing
      B.mulPairing_assoc h₁ h₂ h₃ h₄) x y z

/-- Graded commutativity via the cup-one homotopy. -/
theorem cupProduct_comm {i j n : ℕ} (h : i + j = n) (x : B.algebraComplex.homology i)
    (y : B.algebraComplex.homology j) :
    B.cupProduct j i n ((add_comm j i).trans h) y x =
      ((-1 : ℤ) ^ (i * j)) • B.cupProduct i j n h x y := by
  rw [← Int.cast_smul_eq_zsmul A]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_comm_of_sub_mem_range
    B.mulPairing.cupBilin B.mulPairing.d_cupBilin B.mulPairing.cupBilin B.mulPairing.d_cupBilin
    (n - 1) h _ (fun a b ha hb ↦ by
      rw [Int.cast_smul_eq_zsmul]
      exact B.mulPairing.cupBilin_sub_zsmul_cupBilin_mem_range B.mulPairing
        B.mulPairing_comm h a b ha hb) x y

/-- A degree-zero element is a cocycle exactly when its two images agree. -/
theorem algebraComplex_d_zero_iff (x : B.obj ⦋0⦌) :
    (B.algebraComplex.d 0 1).hom x = 0 ↔ (B.δ 0).hom x = (B.δ 1).hom x := by
  have he : B.algebraComplex.d 0 1 = B.modules.δ 0 - B.modules.δ 1 := by
    erw [alternatingCofaceMapComplex_obj_d, AlternatingCofaceMapComplex.objD,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, sub_eq_add_neg]
  rw [he]
  exact (show (B.δ 0).hom x - (B.δ 1).hom x = 0 ↔ _ from sub_eq_zero)

/-- A degree-zero element whose two images agree is a cocycle. -/
theorem algebraComplex_d_zero {x : B.obj ⦋0⦌} (hx : (B.δ 0).hom x = (B.δ 1).hom x) :
    (B.algebraComplex.d 0 1).hom x = 0 := by
  exact (B.algebraComplex_d_zero_iff x).mpr hx

/-- The degree-zero class of a compatible element. -/
@[expose] def classZero (x : B.obj ⦋0⦌) (hx : (B.δ 0).hom x = (B.δ 1).hom x) :
    B.algebraComplex.homology 0 :=
  (B.algebraComplex.homologyπ 0).hom
    (B.algebraComplex.moduleCatCyclesMk x 1 (by simp) (B.algebraComplex_d_zero hx))

/-- The class of the multiplicative identity. -/
@[expose] def cupUnit : B.algebraComplex.homology 0 :=
  B.classZero 1 (by rw [map_one, map_one])

theorem cupUnit_left (j : ℕ) (y : B.algebraComplex.homology j) :
    B.cupProduct 0 j j (zero_add j) B.cupUnit y = y := by
  refine TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left
    B.mulPairing.cupBilin B.mulPairing.d_cupBilin (1 : B.obj ⦋0⦌)
    (B.algebraComplex_d_zero (by rw [map_one, map_one])) ?_ y
  apply B.mulPairing.cupBilin_unit_left
  intro n b
  change B.obj ⦋n⦌ at b
  let α : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 0 (Nat.zero_le n)
  exact (B.mulPairing_tmul _ ((B.map α).hom 1) b).trans (by rw [map_one, one_mul])

theorem cupUnit_right (i : ℕ) (x : B.algebraComplex.homology i) :
    B.cupProduct i 0 i (add_zero i) x B.cupUnit = x := by
  refine TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right
    B.mulPairing.cupBilin B.mulPairing.d_cupBilin (1 : B.obj ⦋0⦌)
    (B.algebraComplex_d_zero (by rw [map_one, map_one])) ?_ x
  apply B.mulPairing.cupBilin_unit_right
  intro n a
  change B.obj ⦋n⦌ at a
  let α : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval n 0 (by omega)
  exact (B.mulPairing_tmul _ a ((B.map α).hom 1)).trans (by rw [map_one, mul_one])

/-- In coordinates, the Alexander–Whitney product uses the front and back faces. -/
theorem mulPairing_cupBilin_apply {i j n : ℕ} (h : i + j = n) (a : B.obj ⦋i⦌)
    (b : B.obj ⦋j⦌) :
    B.mulPairing.cupBilin i j n h a b =
      (B.map (SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ n))).hom a *
        (B.map (SimplexCategory.subinterval i j h.le)).hom b :=
  (B.mulPairing.cupBilin_apply i j n h a b).trans (B.mulPairing_tmul _ _ _)

variable {B} {D : CosimplicialObject (CommAlgCat.{u} A)}

/-- A morphism of cosimplicial algebras preserves the cup product of cochains. -/
theorem map_mulPairing_cupBilin (φ : B ⟶ D) (i j n : ℕ) (h : i + j = n)
    (a : B.obj ⦋i⦌) (b : B.obj ⦋j⦌) :
    (φ.app ⦋n⦌).hom (B.mulPairing.cupBilin i j n h a b) =
      D.mulPairing.cupBilin i j n h ((φ.app ⦋i⦌).hom a) ((φ.app ⦋j⦌).hom b) := by
  have e {m : SimplexCategory} (α : m ⟶ ⦋n⦌) (x : B.obj m) :
      (φ.app ⦋n⦌).hom ((B.map α).hom x) = (D.map α).hom ((φ.app m).hom x) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (φ.naturality α)) x
  erw [mulPairing_cupBilin_apply, mulPairing_cupBilin_apply, map_mul, e, e]

end CategoryTheory.CosimplicialObject
