/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.CategoryAlgebra
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor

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

When `C` is linear over a commutative ring `R`, the category algebra is an `R`-algebra, and the
underlying abelian group of the `R`-module `M ⊗_Λ N` is identified in the same way with the coend
tensor product, naturally in both modules (`TauCeti.CategoryAlgebra.functorForgetIso`). Since the
scalar endomorphisms `r • 𝟙 x` act on the pieces `e_x N` as the scalars `r • 1` of `Λ`, this
comparison is `R`-linear: the `R`-module `M ⊗_Λ N` is the `R`-linear coend tensor product
`ModCat.linearTensor R` (`TauCeti.CategoryAlgebra.functorLinearIso`). Deriving these comparisons in
the left module compares `Tor` over `C` with `Tor` over `Λ`.

For the one-object category `SingleObj Aᵐᵒᵖ` of a ring `A`, the analogous comparison with the
balanced tensor product over `A` is `ModuleCat.tensorObjSingleObjIso`.

## Main definitions

* `ModuleCat.tensorObjCategoryAlgebraIso M N`: the isomorphism
  `(x ↦ M e_x) ⊗_C (x ↦ e_x N) ≅ M ⊗_Λ N`.
* `TauCeti.CategoryAlgebra.functorForgetIso R C`: the balanced tensor product bifunctor over `Λ`,
  formed over `R` and valued in abelian groups, is the coend tensor product bifunctor over `C`.
* `TauCeti.CategoryAlgebra.functorLinearIso R C`: the balanced tensor product bifunctor over `Λ`,
  valued in `R`-modules, is the `R`-linear coend tensor product bifunctor over `C`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, pp. 26–27 (the
  tensor product of functors) and §7, Theorem 7.1, p. 33, and p. 37 (the category algebra of a
  category with finitely many objects, under which the tensor product of functors becomes the
  tensor product of modules); §11, pp. 50–52 (modules and tensor products over a category linear
  over a commutative ring).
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

/-- The inclusion of the piece `e_x N` into `N`. -/
private def leftVal (x : C) : (leftFunctor N).obj.obj (op x) →ₗ[ℤ] N :=
  Submodule.subtype _

/-- Left multiplication by `e_x`, as a map from `N` onto its piece `e_x N`. -/
private def leftCorner (x : C) : N →ₗ[ℤ] (leftFunctor N).obj.obj (op x) :=
  smulTopRetraction (S := ℤ) (single x x (𝟙 x))

private theorem leftVal_apply (x : C) (n : (leftFunctor N).obj.obj (op x)) :
    leftVal x n = n.val :=
  Submodule.subtype_apply n

private theorem leftVal_leftCorner (x : C) (n : N) :
    leftVal x (leftCorner x n) = single x x (𝟙 x) • n :=
  coe_smulTopRetraction_apply _ n

private theorem leftVal_injective (x : C) :
    Function.Injective (leftVal (N := N) x) :=
  Subtype.val_injective

/-- A morphism `f : x ⟶ y` acts on the left `C`-module `x ↦ e_x N` by left multiplication by
the matrix unit of `f`. -/
private theorem leftVal_map {x y : C} (f : x ⟶ y) (n : (leftFunctor N).obj.obj (op y)) :
    leftVal x ((leftFunctor N).obj.map f.op n) = single x y f • leftVal y n := by
  rw [leftVal_apply, leftVal_apply]
  -- `leftFunctor N` is definitionally `(toModCat C).obj N` (`moduleCatEquivModCat_functor`).
  exact coe_toModCat_obj_map_apply f.op n

private theorem leftCorner_leftVal (x : C) (n : (leftFunctor N).obj.obj (op x)) :
    leftCorner x (leftVal x n) = n :=
  LinearMap.congr_fun ((isIdempotentElem_single_id x).smulTopRetraction_comp_subtype (S := ℤ)) n

-- The next three are the public `smulTopRetraction_single_id_*` lemmas, restated for
-- `leftCorner` and `leftFunctor N`: these are definitionally `smulTopRetraction` and
-- `(toModCat C).obj N` (`moduleCatEquivModCat_functor`). `leftCorner` gives its values the type of
-- the pieces of `leftFunctor N`; written with `smulTopRetraction`, the pure tensors below are not
-- type-correct at the transparency `rw` uses.
private theorem leftCorner_leftVal_of_ne {x y : C} (h : y ≠ x)
    (n : (leftFunctor N).obj.obj (op x)) : leftCorner y (leftVal x n) = 0 :=
  smulTopRetraction_single_id_coe_of_ne h n

private theorem map_leftCorner {y z : C} (f : y ⟶ z) (n : N) :
    (leftFunctor N).obj.map f.op (leftCorner z n) = leftCorner y (single y z f • n) :=
  (smulTopRetraction_single_id_single_smul f n).symm

private theorem leftCorner_single_smul_of_ne {x y z : C} (h : x ≠ y) (f : y ⟶ z) (n : N) :
    leftCorner x (single y z f • n) = 0 :=
  smulTopRetraction_single_id_single_smul_of_ne h f n

/-- The bilinear maps `(m, n) ↦ m ⊗ n` on the pieces `M e_x` and `e_x N`. -/
private def fromCoendBilinear (x : C) : (rightFunctor M).obj.obj (op (op x)) →ₗ[ℤ]
    (leftFunctor N).obj.obj (op x) →ₗ[ℤ] BalancedTensorProduct ℤ (CategoryAlgebra C) M N :=
  -- `(BalancedTensorProduct.mk ℤ _).compl₁₂` needs `SMulCommClass ℤ ℤ` for the quotient's own
  -- `ℤ`-module structure, which instance search does not find (it is not reducibly
  -- `AddCommGroup.toIntModule`), so precompose on `M ⊗[ℤ] N` and then take the quotient.
  ((TensorProduct.mk ℤ M N).compl₁₂ (rightPieceSubtype M x) (leftVal x)).compr₂
    (BalancedTensorProduct.mkQ ℤ (CategoryAlgebra C))

private theorem fromCoendBilinear_apply (x : C) (m : (rightFunctor M).obj.obj (op (op x)))
    (n : (leftFunctor N).obj.obj (op x)) :
    fromCoendBilinear x m n = tmul ℤ (CategoryAlgebra C) (rightPieceSubtype M x m) (leftVal x n) :=
  BalancedTensorProduct.mkQ_tmul ..

variable [EssentiallySmall.{w} C]

/-- The comparison map `m ⊗ n ↦ m ⊗ n` from the coend tensor product to the balanced one. -/
private def fromCoend : ModCat.tensorObj (rightFunctor M) (leftFunctor N) ⟶
    AddCommGrpCat.of (BalancedTensorProduct ℤ (CategoryAlgebra C) M N) :=
  ModCat.tensorDesc (fromCoendBilinear (M := M) (N := N)) fun x y f m n ↦ by
    simp only [fromCoendBilinear_apply, rightPieceSubtype_map, leftVal_map]
    exact balance ℤ _ _ _ _

private theorem fromCoend_tmul (x : C) (m : (rightFunctor M).obj.obj (op (op x)))
    (n : (leftFunctor N).obj.obj (op x)) :
    fromCoend (ModCat.tmul x m n) =
      tmul ℤ (CategoryAlgebra C) (rightPieceSubtype M x m) (leftVal x n) := by
  unfold fromCoend
  exact (ModCat.tensorDesc_tmul _ _ x m n).trans (fromCoendBilinear_apply x m n)

/-- The bilinear map `(m, n) ↦ ∑_x (m e_x) ⊗ (e_x n)` into the coend tensor product. -/
private def toCoendBilinear :
    M →ₗ[ℤ] N →ₗ[ℤ] ModCat.tensorObj (rightFunctor M) (leftFunctor N) :=
  ∑ᶠ x, (ModCat.tmulLinear x).compl₁₂ (rightPieceRetraction M x) (leftCorner x)

private theorem toCoendBilinear_apply [Fintype C] (m : M) (n : N) :
    toCoendBilinear m n = ∑ x, ModCat.tmul x (rightPieceRetraction M x m) (leftCorner x n) := by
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
        rw [rightPieceRetraction_op_single_smul_of_ne (Ne.symm hx), ModCat.zero_tmul]) (by simp),
      Finset.sum_eq_single y (fun x _ hx ↦ by
        rw [leftCorner_single_smul_of_ne hx, ModCat.tmul_zero]) (by simp),
      rightPieceRetraction_op_single_smul, ModCat.tmul_balance, map_leftCorner]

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
      rightPieceRetraction_rightPieceSubtype, leftCorner_leftVal]
  inv_hom_id := AddCommGrpCat.ext fun z ↦ by
    have := Fintype.ofFinite C
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply]
    induction z using BalancedTensorProduct.induction_on with
    | ht m n =>
      rw [toCoend_tmul, toCoendBilinear_apply, map_sum]
      -- Each summand is `(m e_x) ⊗ (e_x n) = m ⊗ (e_x n)`, and the `e_x` sum to `1`.
      calc _ = ∑ x, tmul ℤ (CategoryAlgebra C) m (single x x (𝟙 x) • n) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [fromCoend_tmul, rightPieceSubtype_rightPieceRetraction, leftVal_leftCorner,
                balance, smul_smul, (isIdempotentElem_single_id x).eq]
        _ = _ := by
          rw [← BalancedTensorProduct.tmul_sum, sum_smul_eq_self_of_sum_eq_one one_eq_sum.symm]
    | ha x y hx hy => rw [map_add, map_add, hx, hy]

-- Apply the pure-tensor rules before simplifying the functors in their left-hand sides.
/-- The comparison sends the class of a pure tensor at `x` to the balanced pure tensor. -/
@[simp↓]
theorem tensorObjCategoryAlgebraIso_hom_tmul (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x)))
    (n : ((moduleCatEquivModCat C).functor.obj N).obj.obj (op x)) :
    (tensorObjCategoryAlgebraIso M N).hom (ModCat.tmul x m n) =
      tmul ℤ (CategoryAlgebra C) (rightPieceSubtype M x m) n.val := by
  rw [← leftVal_apply]
  exact fromCoend_tmul x m n

/-- The inverse comparison sends `m ⊗ n` to `∑_x (m e_x) ⊗ (e_x n)`. -/
@[simp↓]
theorem tensorObjCategoryAlgebraIso_inv_tmul [Fintype C] (m : M) (n : N) :
    (tensorObjCategoryAlgebraIso M N).inv (tmul ℤ (CategoryAlgebra C) m n) =
      ∑ x, ModCat.tmul x (rightPieceRetraction M x m)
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
  -- On the pieces, `f` and `g` act through their restrictions; `(moduleCatEquivModCat C).functor`
  -- is definitionally `toModCat C` (`moduleCatEquivModCat_functor`). Neither `rw` nor `simp` with
  -- `BalancedTensorProduct.map_tmul` matches this goal up to instances, so it is applied as a term.
  rw [rightPieceSubtype_functor_map_app]
  refine (congrArg (tmul ℤ (CategoryAlgebra C) (f (rightPieceSubtype M x m)))
    (coe_toModCat_map_app_apply g (op x) n)).trans ?_
  exact (BalancedTensorProduct.map_tmul (A := CategoryAlgebra C) (f.hom.restrictScalars ℤ)
    (g.hom.restrictScalars ℤ) _ _ _ _).symm

end ModuleCat

namespace TauCeti.CategoryAlgebra

variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Finite C]
  [Linear R C] [EssentiallySmall.{w} C]

variable (C) in
/-- **The balanced tensor product over the category algebra is the coend tensor product.** The
balanced tensor product bifunctor over `CategoryAlgebra C`, formed over `R` and valued in abelian
groups, is the coend tensor product bifunctor over `C` along Mitchell's equivalences
`moduleCatMulOppositeEquivModCatOp` and `moduleCatEquivModCat`, naturally in both modules. -/
def functorForgetIso :
    BalancedTensorProduct.functor.{w} R (CategoryAlgebra C) ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.tensor ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  BalancedTensorProduct.functorForgetIsoOfIntIso R _ (ModuleCat.tensorObjCategoryAlgebraIso · ·)
    fun f g ↦ ModuleCat.tensorObjCategoryAlgebraIso_naturality f g

@[simp]
theorem functorForgetIso_hom_app_app (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C)) :
    ((functorForgetIso R C).hom.app M).app N =
      (BalancedTensorProduct.tensorObjForgetIntIso R M N).hom ≫
        (ModuleCat.tensorObjCategoryAlgebraIso M N).inv :=
  BalancedTensorProduct.functorForgetIsoOfIntIso_hom_app_app R _ _ _ M N

@[simp]
theorem functorForgetIso_inv_app_app (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C)) :
    ((functorForgetIso R C).inv.app M).app N =
      (ModuleCat.tensorObjCategoryAlgebraIso M N).hom ≫
        (BalancedTensorProduct.tensorObjForgetIntIso R M N).inv :=
  BalancedTensorProduct.functorForgetIsoOfIntIso_inv_app_app R _ _ _ M N

/-- The inverse of `functorForgetIso` sends the class of a pure tensor at `x` to the balanced pure
tensor. -/
@[simp↓]
theorem functorForgetIso_inv_app_app_tmul (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C)) (x : C)
    (m : ((moduleCatMulOppositeEquivModCatOp C).functor.obj M).obj.obj (op (op x)))
    (n : ((moduleCatEquivModCat C).functor.obj N).obj.obj (op x)) :
    letI := BalancedTensorProduct.moduleRight R M
    letI := BalancedTensorProduct.moduleLeft R N
    ((functorForgetIso R C).inv.app M).app N (ModCat.tmul x m n) =
      BalancedTensorProduct.tmul R (CategoryAlgebra C) (rightPieceSubtype M x m) n.val := by
  simp only [functorForgetIso_inv_app_app]
  -- The composite is applied by `comp_apply` up to unfolding `functor_obj_obj`, which `rw`
  -- cannot see through, so the two pure-tensor rules are chained as terms.
  exact (congrArg (BalancedTensorProduct.tensorObjForgetIntIso R M N).inv
    (ModuleCat.tensorObjCategoryAlgebraIso_hom_tmul x m n)).trans
      (BalancedTensorProduct.tensorObjForgetIntIso_inv_tmul R M N _ _)

/-- The comparison from the coend tensor product to the balanced tensor product over the category
algebra commutes with the actions of `R`: on the coend side `r` acts through `r • 𝟙` on the left
`C`-module, on the balanced side through `algebraMap R Λ r` on the left `Λ`-module. -/
private theorem functorForgetIso_inv_app_app_smul (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C)) (r : R)
    (y : ((ModCat.linearTensor R).obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M)).obj
      ((moduleCatEquivModCat.{w} C).functor.obj N)) :
    ((functorForgetIso R C).inv.app M).app N (r • y) =
      HSMul.hSMul (β := ((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).obj N) r
        (((functorForgetIso R C).inv.app M).app N y) := by
  have key : (ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M)).map
        (AdditiveFunctor.smulEnd R r ((moduleCatEquivModCat.{w} C).functor.obj N)) ≫
          ((functorForgetIso R C).inv.app M).app N =
      ((functorForgetIso R C).inv.app M).app N ≫
        ((((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).obj N).smul r).asHom := by
    ext X x n
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, ModCat.tensor_obj_map_tmul,
      AdditiveFunctor.smulEnd_hom_app, functorForgetIso_inv_app_app_tmul,
      functorForgetIso_inv_app_app_tmul]
    let := BalancedTensorProduct.moduleRight R M
    let := BalancedTensorProduct.moduleLeft R N
    exact (congrArg (BalancedTensorProduct.tmul R (CategoryAlgebra C) _)
      ((coe_toModCat_obj_map_smul_id_apply r (op X) n).trans
        (BalancedTensorProduct.moduleLeft_smul R N r n.val).symm)).trans
          (BalancedTensorProduct.tmul_smul R (CategoryAlgebra C) r _ _)
  rw [ModCat.linearTensor_smul]
  exact ConcreteCategory.congr_hom key y

/-- The comparison `functorForgetIso` from the coend side, at a fixed right module, as a natural
isomorphism of abelian-group functors whose source is the `R`-linear coend tensor product. -/
private abbrev functorForgetIsoInvApp (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ) :
    Functor.moduleCoeff ((moduleCatEquivModCat.{w} C).functor ⋙
        (ModCat.linearTensor R).obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M)) ≅
      Functor.moduleCoeff ((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M) :=
  Functor.isoWhiskerLeft (moduleCatEquivModCat.{w} C).functor
      ((ModCat.linearTensorForgetIso R).app _) ≪≫ ((functorForgetIso R C).app M).symm

private theorem functorForgetIsoInvApp_hom_app_apply (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C))
    (y : ((ModCat.linearTensor R).obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M)).obj
      ((moduleCatEquivModCat.{w} C).functor.obj N)) :
    (functorForgetIsoInvApp R M).hom.app N y = ((functorForgetIso R C).inv.app M).app N y :=
  congrArg (((functorForgetIso R C).inv.app M).app N)
    (ModCat.linearTensorForgetIso_hom_app_app_apply R _ _ y)

private theorem functorForgetIsoInvApp_inv_app_apply (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C))
    (z : ((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).obj N) :
    (functorForgetIsoInvApp R M).inv.app N z = ((functorForgetIso R C).hom.app M).app N z :=
  ModCat.linearTensorForgetIso_inv_app_app_apply R _ _ _

variable (C) in
/-- **The balanced tensor product over the category algebra is the `R`-linear coend tensor
product.** For an `R`-linear category `C` with finitely many objects, the balanced tensor product
bifunctor over `Λ = CategoryAlgebra C`, valued in `R`-modules, is the `R`-linear coend tensor
product bifunctor `ModCat.linearTensor R` over `C` along Mitchell's equivalences
`moduleCatMulOppositeEquivModCatOp` and `moduleCatEquivModCat`, naturally in both modules. Its
underlying maps are those of `functorForgetIso` (`functorLinearIso_hom_app_app_apply`). -/
def functorLinearIso :
    BalancedTensorProduct.functor.{w} R (CategoryAlgebra C) ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.linearTensor R ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  NatIso.ofComponents
    (fun M ↦ (Functor.isoOfModuleCoeffIso (functorForgetIsoInvApp R M) fun N r y ↦
      (functorForgetIsoInvApp_hom_app_apply R M N (r • y)).trans
        ((functorForgetIso_inv_app_app_smul R M N r y).trans
          (congrArg _ (functorForgetIsoInvApp_hom_app_apply R M N y).symm))).symm)
    fun f ↦ by
      ext N z
      simp only [NatTrans.comp_app, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
        Functor.isoOfModuleCoeffIso_inv_app_apply]
      -- Both sides are the two sides of the naturality square of `functorForgetIso` at `f`.
      exact (functorForgetIsoInvApp_inv_app_apply R _ N _).trans
        ((ConcreteCategory.congr_hom
          (NatTrans.congr_app ((functorForgetIso R C).hom.naturality f) N) z).trans
          ((ModCat.linearTensor_flip_map_hom_apply R _ _ _).symm.trans
            (congrArg _ (functorForgetIsoInvApp_inv_app_apply R _ N z).symm)))

/-- The `R`-linear comparison `functorLinearIso` has the same underlying maps as
`functorForgetIso`. -/
theorem functorLinearIso_hom_app_app_apply (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C))
    (z : ((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).obj N) :
    ((functorLinearIso R C).hom.app M).app N z = ((functorForgetIso R C).hom.app M).app N z :=
  (Functor.isoOfModuleCoeffIso_inv_app_apply (functorForgetIsoInvApp R M) _ N z).trans
    (functorForgetIsoInvApp_inv_app_apply R M N z)

/-- The inverse of the `R`-linear comparison `functorLinearIso` has the same underlying maps as
the inverse of `functorForgetIso`. -/
theorem functorLinearIso_inv_app_app_apply (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ)
    (N : ModuleCat.{w} (CategoryAlgebra C))
    (y : (((ModCat.linearTensor R).obj
      ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M)).obj
        ((moduleCatEquivModCat.{w} C).functor.obj N))) :
    ((functorLinearIso R C).inv.app M).app N y = ((functorForgetIso R C).inv.app M).app N y :=
  (Functor.isoOfModuleCoeffIso_hom_app_apply (functorForgetIsoInvApp R M) _ N y).trans
    (functorForgetIsoInvApp_hom_app_apply R M N y)

end TauCeti.CategoryAlgebra
