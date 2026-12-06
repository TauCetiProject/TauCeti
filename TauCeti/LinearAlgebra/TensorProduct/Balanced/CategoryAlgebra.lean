/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.CategoryAlgebra
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# The coend tensor product over a category with finitely many objects

Let `C` be a preadditive category with finitely many objects and `Λ = CategoryAlgebra C` its
category algebra. By Mitchell's theorem, left `Λ`-modules `N` are left `C`-modules `x ↦ e_x N`
(`TauCeti.CategoryAlgebra.moduleCatEquivModCat`), and right `Λ`-modules `M` are right
`C`-modules `x ↦ M e_x` (`TauCeti.CategoryAlgebra.moduleCatMulOppositeEquivModCatOp`), where
`e_x = single x x (𝟙 x)`. This file shows that these equivalences carry the coend tensor product
over `C` to the balanced tensor product over `Λ`, formed over `ℤ`:

  `(x ↦ M e_x) ⊗_C (x ↦ e_x N) ≅ M ⊗_Λ N`.

The comparison sends the class of a pure tensor `m ⊗ n` at `x`, with `m ∈ M e_x` and
`n ∈ e_x N`, to `m ⊗ n`; its inverse sends `m ⊗ n` to `∑_x (m e_x) ⊗ (e_x n)`. It is natural in
both modules (`ModuleCat.tensorObjCategoryAlgebraIso_naturality`).

For the one-object category `SingleObj Aᵐᵒᵖ` of a ring `A`, the analogous comparison with the
balanced tensor product over `A` is `ModuleCat.tensorObjSingleObjIso`.

## Main definitions

* `ModuleCat.tensorObjCategoryAlgebraIso M N`: the isomorphism
  `(x ↦ M e_x) ⊗_C (x ↦ e_x N) ≅ M ⊗_Λ N`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, pp. 26–27 (the
  tensor product of functors) and §7, Theorem 7.1, p. 33, and p. 37 (the category algebra of a
  category with finitely many objects, under which the tensor product of functors becomes the
  tensor product of modules).
-/

public section

noncomputable section

open CategoryTheory Opposite TauCeti TauCeti.CategoryAlgebra

universe w v u

namespace ModuleCat

open BalancedTensorProduct (balance lift_tmul tmul)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Finite C]
  {M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ} {N : ModuleCat.{w} (CategoryAlgebra C)}

/-- The right `C`-module `x ↦ M e_x` of a right module `M` over the category algebra. -/
private abbrev rightFunctor (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ) : ModCat.{w} Cᵒᵖ :=
  (moduleCatMulOppositeEquivModCatOp C).functor.obj M

/-- The left `C`-module `x ↦ e_x N` of a left module `N` over the category algebra. -/
private abbrev leftFunctor (N : ModuleCat.{w} (CategoryAlgebra C)) : ModCat.{w} C :=
  (moduleCatEquivModCat C).functor.obj N

/-- The inclusion of the piece `M e_x` into `M`. -/
private def rightVal (x : C) : (rightFunctor M).obj.obj (op (op x)) →ₗ[ℤ] M :=
  Submodule.subtype _

/-- The inclusion of the piece `e_x N` into `N`. -/
private def leftVal (x : C) : (leftFunctor N).obj.obj (op x) →ₗ[ℤ] N :=
  Submodule.subtype _

/-- Right multiplication by `e_x`, as a map from `M` onto its piece `M e_x`. -/
private def rightCorner (x : C) : M →ₗ[ℤ] (rightFunctor M).obj.obj (op (op x)) :=
  smulTopRetraction (S := ℤ) (M := (restrictScalars (opRingEquiv C).toRingHom).obj M)
    (single (op x) (op x) (𝟙 (op x)))

/-- Left multiplication by `e_x`, as a map from `N` onto its piece `e_x N`. -/
private def leftCorner (x : C) : N →ₗ[ℤ] (leftFunctor N).obj.obj (op x) :=
  smulTopRetraction (S := ℤ) (single x x (𝟙 x))

private theorem rightVal_rightCorner (x : C) (m : M) :
    rightVal x (rightCorner x m) = MulOpposite.op (single x x (𝟙 x)) • m := by
  refine (coe_smulTopRetraction_apply (S := ℤ)
    (M := (restrictScalars (opRingEquiv C).toRingHom).obj M) _ m).trans ?_
  exact (restrictScalars.smul_def' _ (single (op x) (op x) (𝟙 (op x))) m).trans
    (congrArg (· • m) (by simp))

private theorem leftVal_leftCorner (x : C) (n : N) :
    leftVal x (leftCorner x n) = single x x (𝟙 x) • n :=
  coe_smulTopRetraction_apply _ n

private theorem rightVal_injective (x : C) :
    Function.Injective (rightVal (M := M) x) :=
  Subtype.val_injective

private theorem leftVal_injective (x : C) :
    Function.Injective (leftVal (N := N) x) :=
  Subtype.val_injective

/-- A morphism `f : x ⟶ y` acts on the right `C`-module `x ↦ M e_x` by right multiplication by
the matrix unit of `f`. -/
private theorem rightVal_map {x y : C} (f : x ⟶ y) (m : (rightFunctor M).obj.obj (op (op x))) :
    rightVal y ((rightFunctor M).obj.map f.op.op m) =
      MulOpposite.op (single x y f) • rightVal x m := by
  refine (coe_toModCat_obj_map_apply
    (M := (restrictScalars (opRingEquiv C).toRingHom).obj M) f.op.op m).trans ?_
  exact (restrictScalars.smul_def' _ (single (op y) (op x) f.op) (rightVal x m)).trans
    (congrArg (· • rightVal x m) (by simp))

/-- A morphism `f : x ⟶ y` acts on the left `C`-module `x ↦ e_x N` by left multiplication by
the matrix unit of `f`. -/
private theorem leftVal_map {x y : C} (f : x ⟶ y) (n : (leftFunctor N).obj.obj (op y)) :
    leftVal x ((leftFunctor N).obj.map f.op n) = single x y f • leftVal y n :=
  rfl

private theorem op_single_id_smul_rightVal (x : C) (m : (rightFunctor M).obj.obj (op (op x))) :
    MulOpposite.op (single x x (𝟙 x)) • rightVal x m = rightVal x m := by
  simpa using (rightVal_map (𝟙 x) m).symm

private theorem single_id_smul_leftVal (x : C) (n : (leftFunctor N).obj.obj (op x)) :
    single x x (𝟙 x) • leftVal x n = leftVal x n := by
  simpa using (leftVal_map (𝟙 x) n).symm

private theorem rightCorner_rightVal (x : C) (m : (rightFunctor M).obj.obj (op (op x))) :
    rightCorner x (rightVal x m) = m :=
  rightVal_injective x (by rw [rightVal_rightCorner, op_single_id_smul_rightVal])

private theorem leftCorner_leftVal (x : C) (n : (leftFunctor N).obj.obj (op x)) :
    leftCorner x (leftVal x n) = n :=
  leftVal_injective x (by rw [leftVal_leftCorner, single_id_smul_leftVal])

private theorem leftCorner_leftVal_of_ne {x y : C} (h : y ≠ x)
    (n : (leftFunctor N).obj.obj (op x)) : leftCorner y (leftVal x n) = 0 :=
  leftVal_injective y (by
    rw [leftVal_leftCorner, map_zero, ← single_id_smul_leftVal x n, smul_smul,
      single_mul_single_of_ne h, zero_smul])

/-- Right multiplication by the matrix unit of `f : y ⟶ z` sends `M` into the piece `M e_z`. -/
private theorem rightCorner_op_single_smul {y z : C} (f : y ⟶ z) (m : M) :
    rightCorner z (MulOpposite.op (single y z f) • m) =
      (rightFunctor M).obj.map f.op.op (rightCorner y m) :=
  rightVal_injective z (by
    rw [rightVal_map, rightVal_rightCorner, rightVal_rightCorner, smul_smul, smul_smul,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, single_mul_single_same,
      single_mul_single_same, Category.comp_id, Category.id_comp])

private theorem rightCorner_op_single_smul_of_ne {x y z : C} (h : z ≠ x) (f : y ⟶ z) (m : M) :
    rightCorner x (MulOpposite.op (single y z f) • m) = 0 :=
  rightVal_injective x (by
    rw [rightVal_rightCorner, map_zero, smul_smul, ← MulOpposite.op_mul,
      single_mul_single_of_ne h, MulOpposite.op_zero, zero_smul])

private theorem map_leftCorner {y z : C} (f : y ⟶ z) (n : N) :
    (leftFunctor N).obj.map f.op (leftCorner z n) = leftCorner y (single y z f • n) :=
  leftVal_injective y (by
    rw [leftVal_map, leftVal_leftCorner, leftVal_leftCorner, smul_smul, smul_smul,
      single_mul_single_same, single_mul_single_same, Category.comp_id, Category.id_comp])

private theorem leftCorner_single_smul_of_ne {x y z : C} (h : x ≠ y) (f : y ⟶ z) (n : N) :
    leftCorner x (single y z f • n) = 0 :=
  leftVal_injective x (by
    rw [leftVal_leftCorner, map_zero, smul_smul, single_mul_single_of_ne h, zero_smul])

/-- The bilinear maps `(m, n) ↦ m ⊗ n` on the pieces `M e_x` and `e_x N`. -/
private def fromCoendBilinear (x : C) : (rightFunctor M).obj.obj (op (op x)) →ₗ[ℤ]
    (leftFunctor N).obj.obj (op x) →ₗ[ℤ] BalancedTensorProduct ℤ (CategoryAlgebra C) M N :=
  LinearMap.mk₂ ℤ (fun m n ↦ tmul ℤ (CategoryAlgebra C) (rightVal x m) (leftVal x n))
    (fun _ _ _ ↦ by rw [map_add, BalancedTensorProduct.add_tmul])
    (fun c m n ↦ by
      rw [map_zsmul]
      exact BalancedTensorProduct.smul_tmul ℤ _ c _ _)
    (fun _ _ _ ↦ by rw [map_add, BalancedTensorProduct.tmul_add])
    (fun c m n ↦ by
      rw [map_zsmul]
      exact BalancedTensorProduct.tmul_smul ℤ _ c _ _)

private theorem fromCoendBilinear_apply (x : C) (m : (rightFunctor M).obj.obj (op (op x)))
    (n : (leftFunctor N).obj.obj (op x)) :
    fromCoendBilinear x m n = tmul ℤ (CategoryAlgebra C) (rightVal x m) (leftVal x n) :=
  rfl

variable [EssentiallySmall.{w} C]

/-- The comparison map `m ⊗ n ↦ m ⊗ n` from the coend tensor product to the balanced one. -/
private def fromCoend : ModCat.tensorObj (rightFunctor M) (leftFunctor N) ⟶
    AddCommGrpCat.of (BalancedTensorProduct ℤ (CategoryAlgebra C) M N) :=
  ModCat.tensorDesc (fromCoendBilinear (M := M) (N := N)) fun x y f m n ↦ by
    simp only [fromCoendBilinear_apply, rightVal_map, leftVal_map]
    exact balance ℤ _ _ _ _

private theorem fromCoend_tmul (x : C) (m : (rightFunctor M).obj.obj (op (op x)))
    (n : (leftFunctor N).obj.obj (op x)) :
    fromCoend (ModCat.tmul x m n) = tmul ℤ (CategoryAlgebra C) (rightVal x m) (leftVal x n) := by
  unfold fromCoend
  exact ModCat.tensorDesc_tmul _ _ x m n

/-- The bilinear map `(m, n) ↦ ∑_x (m e_x) ⊗ (e_x n)` into the coend tensor product. -/
private def toCoendBilinear :
    M →ₗ[ℤ] N →ₗ[ℤ] ModCat.tensorObj (rightFunctor M) (leftFunctor N) :=
  ∑ᶠ x, (ModCat.tmulLinear x).compl₁₂ (rightCorner x) (leftCorner x)

private theorem toCoendBilinear_apply [Fintype C] (m : M) (n : N) :
    toCoendBilinear m n = ∑ x, ModCat.tmul x (rightCorner x m) (leftCorner x n) := by
  simp [toCoendBilinear, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

/-- The bilinear map `toCoendBilinear` is balanced over the category algebra. -/
private theorem toCoendBilinear_balance (a : CategoryAlgebra C) (m : M) (n : N) :
    toCoendBilinear (MulOpposite.op a • m) n = toCoendBilinear m (a • n) := by
  have := Fintype.ofFinite C
  induction a using CategoryAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_smul, ha, hb]
  | hsingle y z f =>
    rw [toCoendBilinear_apply, toCoendBilinear_apply,
      Finset.sum_eq_single z (fun x _ hx ↦ by
        rw [rightCorner_op_single_smul_of_ne (Ne.symm hx), ModCat.zero_tmul]) (by simp),
      Finset.sum_eq_single y (fun x _ hx ↦ by
        rw [leftCorner_single_smul_of_ne hx, ModCat.tmul_zero]) (by simp),
      rightCorner_op_single_smul, ModCat.tmul_balance, map_leftCorner]

/-- The inverse comparison map `m ⊗ n ↦ ∑_x (m e_x) ⊗ (e_x n)`. -/
private def toCoend : AddCommGrpCat.of (BalancedTensorProduct ℤ (CategoryAlgebra C) M N) ⟶
    ModCat.tensorObj (rightFunctor M) (leftFunctor N) :=
  AddCommGrpCat.ofHom
    (BalancedTensorProduct.lift toCoendBilinear toCoendBilinear_balance).toAddMonoidHom

private theorem toCoend_tmul (m : M) (n : N) :
    toCoend (tmul ℤ (CategoryAlgebra C) m n) = toCoendBilinear m n :=
  lift_tmul toCoendBilinear toCoendBilinear_balance m n

variable (M N) in
/-- **The coend tensor product over a category with finitely many objects is the balanced tensor
product over its category algebra.** For a right module `M` and a left module `N` over the
category algebra `Λ` of `C`, the tensor product over `C` of the right `C`-module `x ↦ M e_x` and
the left `C`-module `x ↦ e_x N` is `M ⊗_Λ N`, formed over `ℤ`. A pure tensor `m ⊗ n` at `x`
corresponds to `m ⊗ n` (`ModuleCat.tensorObjCategoryAlgebraIso_hom_tmul`), and `m ⊗ n`
corresponds to `∑_x (m e_x) ⊗ (e_x n)` (`ModuleCat.tensorObjCategoryAlgebraIso_inv_tmul`). -/
def tensorObjCategoryAlgebraIso :
    ModCat.tensorObj ((moduleCatMulOppositeEquivModCatOp C).functor.obj M)
        ((moduleCatEquivModCat C).functor.obj N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ (CategoryAlgebra C) M N) where
  hom := fromCoend
  inv := toCoend
  hom_inv_id := ModCat.tensorObj_hom_ext fun x m n ↦ by
    have := Fintype.ofFinite C
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, fromCoend_tmul, toCoend_tmul,
      toCoendBilinear_apply, Finset.sum_eq_single x (fun y _ hy ↦ by
        rw [leftCorner_leftVal_of_ne hy, ModCat.tmul_zero]) (by simp),
      rightCorner_rightVal, leftCorner_leftVal]
  inv_hom_id := by
    have := Fintype.ofFinite C
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply BalancedTensorProduct.hom_ext
    intro m n
    have h : (toCoend ≫ fromCoend) (tmul ℤ (CategoryAlgebra C) m n) =
        tmul ℤ (CategoryAlgebra C) m n := by
      rw [AddCommGrpCat.comp_apply, toCoend_tmul, toCoendBilinear_apply, map_sum]
      -- Each summand is `(m e_x) ⊗ (e_x n) = m ⊗ (e_x n)`, and the `e_x` sum to `1`.
      calc _ = ∑ x, tmul ℤ (CategoryAlgebra C) m (single x x (𝟙 x) • n) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [fromCoend_tmul, rightVal_rightCorner, leftVal_leftCorner, balance, smul_smul,
                (isIdempotentElem_single_id x).eq]
        _ = _ := by
          rw [← BalancedTensorProduct.tmul_sum, sum_smul_eq_self_of_sum_eq_one one_eq_sum.symm]
    exact (congrFun (AddMonoidHom.coe_toIntLinearMap _) _).trans h

/-- The comparison sends the class of a pure tensor at `x` to the balanced pure tensor. -/
@[simp]
theorem tensorObjCategoryAlgebraIso_hom_tmul (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x)))
    (n : ((moduleCatEquivModCat C).functor.obj N).obj.obj (op x)) :
    (tensorObjCategoryAlgebraIso M N).hom (ModCat.tmul x m n) =
      tmul ℤ (CategoryAlgebra C) (M := M) m.val n.val :=
  fromCoend_tmul x m n

/-- The inverse comparison sends `m ⊗ n` to `∑_x (m e_x) ⊗ (e_x n)`. -/
@[simp]
theorem tensorObjCategoryAlgebraIso_inv_tmul [Fintype C] (m : M) (n : N) :
    (tensorObjCategoryAlgebraIso M N).inv (tmul ℤ (CategoryAlgebra C) m n) =
      ∑ x, ModCat.tmul x
        (smulTopRetraction (S := ℤ) (M := (restrictScalars (opRingEquiv C).toRingHom).obj M)
          (single (op x) (op x) (𝟙 (op x))) m)
        (smulTopRetraction (S := ℤ) (single x x (𝟙 x)) n) :=
  (toCoend_tmul m n).trans (toCoendBilinear_apply m n)

/-- The comparison is natural in both modules. -/
theorem tensorObjCategoryAlgebraIso_naturality {M' : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ}
    {N' : ModuleCat.{w} (CategoryAlgebra C)} (f : M ⟶ M') (g : N ⟶ N') :
    (ModCat.tensor.map ((moduleCatMulOppositeEquivModCatOp C).functor.map f)).app
        ((moduleCatEquivModCat C).functor.obj N) ≫
      (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp C).functor.obj M')).map
        ((moduleCatEquivModCat C).functor.map g) ≫
      (tensorObjCategoryAlgebraIso M' N').hom =
    (tensorObjCategoryAlgebraIso M N).hom ≫ AddCommGrpCat.ofHom
      (BalancedTensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a m ↦ f.hom.map_smul (MulOpposite.op a) m)
        (fun a n ↦ g.hom.map_smul a n)).toAddMonoidHom := by
  apply ModCat.tensorObj_hom_ext
  intro x m n
  simp only [CategoryTheory.comp_apply, ModCat.tensor_map_app_tmul, ModCat.tensor_obj_map_tmul]
  rw [tensorObjCategoryAlgebraIso_hom_tmul, tensorObjCategoryAlgebraIso_hom_tmul,
    AddCommGrpCat.ofHom_apply, LinearMap.toAddMonoidHom_coe]
  -- On the pieces, `f` and `g` act through their restrictions.
  refine (congrArg₂ (tmul ℤ (CategoryAlgebra C) (M := M') (N := N'))
    (coe_toModCat_map_app_apply ((restrictScalars (opRingEquiv C).toRingHom).map f) (op (op x)) m)
    (coe_toModCat_map_app_apply g (op x) n)).trans ?_
  exact (BalancedTensorProduct.map_tmul (A := CategoryAlgebra C) (f.hom.restrictScalars ℤ)
    (g.hom.restrictScalars ℤ) _ _ (M := M) m.val n.val).symm

end ModuleCat
