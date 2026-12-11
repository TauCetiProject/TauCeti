/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Factors

/-!
# Quadratic presentation of the tensor-length product

The pure and mixed relation families present the existing braided tensor product.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct RelativeQuadraticAlgebra

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "genEquiv" => generatorEquiv k A B V W
local notation "mkGen" => GeneratorModule.mk k A B V W
local notation "D" => fourBlocks k A B V W
local notation "Q" => productRelations R P q
local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W

local notation "Z" => lengthProduct R P q
local notation "tp" =>
  BraidedTensorProduct.tmul (lengthPiece R) (lengthPiece P) (AddChar.natBichar q)
local notation "iL" => BraidedTensorProduct.includeLeft (lengthPiece R) (lengthPiece P)
  (AddChar.natBichar q)
local notation "iR" => BraidedTensorProduct.includeRight (lengthPiece R) (lengthPiece P)
  (AddChar.natBichar q)

private def productBase : C →ₐ[k] Z :=
  _root_.Algebra.TensorProduct.lift ((iL).comp (base R)) ((iR).comp (base P)) (by
    intro a b
    apply Commute.symm
    -- The native crossing theorem is stated as an equation on the evaluated inclusions.
    change iR (base P b) * iL (base R a) = iL (base R a) * iR (base P b)
    simpa using BraidedTensorProduct.includeRight_mul_includeLeft_of_mem _ _ (AddChar.natBichar q)
      (base_mem_lengthPiece_zero R a) (base_mem_lengthPiece_zero P b))

private theorem productBase_tmul (a : A) (b : B) :
    productBase R P q (a ⊗ₜ[k] b) = tp (base R a) (base P b) := by simp [productBase]

private def linearLeft : (V ⊗[k] B) →ₗ[k] Z :=
  (BraidedTensorProduct.ofLinearEquiv _ _ (AddChar.natBichar q)).toLinearMap.comp
    (TensorProduct.map (ι R) (base P).toLinearMap)

private def linearRight : (A ⊗[k] W) →ₗ[k] Z :=
  (BraidedTensorProduct.ofLinearEquiv _ _ (AddChar.natBichar q)).toLinearMap.comp
    (TensorProduct.map (base R).toLinearMap (ι P))

private theorem linearLeft_tmul (v : V) (b : B) :
    linearLeft R P q (v ⊗ₜ[k] b) = tp (ι R v) (base P b) := by simp [linearLeft]

private theorem linearRight_tmul (a : A) (w : W) :
    linearRight R P q (a ⊗ₜ[k] w) = tp (base R a) (ι P w) := by simp [linearRight]

private def productGen : G →ₗ[k] Z :=
  ((linearLeft R P q).coprod (linearRight R P q)).comp (genEquiv).toLinearMap

open scoped TauCeti.Algebra.TensorProduct.External in
private theorem linearLeft_smul (c : C) (x : V ⊗[k] B) :
    linearLeft R P q (c • x) = productBase R P q c * linearLeft R P q x := by
  apply (linearLeft R P q).map_external_smul_of_tmul (productBase R P q)
  intro a b v w
  simp [linearLeft_tmul, productBase_tmul,
    BraidedTensorProduct.tmul_mul_tmul_of_mem_zero_left _ _ _ _ (base_mem_lengthPiece_zero P _)]

open scoped TauCeti.Algebra.TensorProduct.External in
private theorem linearRight_smul (c : C) (x : A ⊗[k] W) :
    linearRight R P q (c • x) = productBase R P q c * linearRight R P q x := by
  apply (linearRight R P q).map_external_smul_of_tmul (productBase R P q)
  intro a b v w
  simp [linearRight_tmul, productBase_tmul,
    BraidedTensorProduct.tmul_mul_tmul_of_mem_zero_left _ _ _ _ (base_mem_lengthPiece_zero P _)]

private theorem productGen_smul (c : C) (x : G) :
    productGen R P q (c • x) = productBase R P q c * productGen R P q x := by
  simp [productGen, linearLeft_smul, linearRight_smul, mul_add]

open scoped TauCeti.Algebra.TensorProduct.External in
private theorem linearLeft_op_smul (c : C) (x : V ⊗[k] B) :
    linearLeft R P q (op c • x) = linearLeft R P q x * productBase R P q c := by
  apply (linearLeft R P q).map_external_op_smul_of_tmul (productBase R P q)
  intro a b v w
  simp [linearLeft_tmul, productBase_tmul,
    BraidedTensorProduct.tmul_mul_tmul_of_mem_zero_left _ _ _ _ (base_mem_lengthPiece_zero P _),
    MulOpposite.smul_eq_mul_unop]

open scoped TauCeti.Algebra.TensorProduct.External in
private theorem linearRight_op_smul (c : C) (x : A ⊗[k] W) :
    linearRight R P q (op c • x) = linearRight R P q x * productBase R P q c := by
  apply (linearRight R P q).map_external_op_smul_of_tmul (productBase R P q)
  intro a b v w
  simp [linearRight_tmul, productBase_tmul,
    BraidedTensorProduct.tmul_mul_tmul_of_mem_zero_right _ _ _ _ _ (base_mem_lengthPiece_zero R _),
    MulOpposite.smul_eq_mul_unop]

private theorem productGen_op_smul (c : C) (x : G) :
    productGen R P q (op c • x) = productGen R P q x * productBase R P q c := by
  simp [productGen, linearLeft_op_smul, linearRight_op_smul, add_mul]

private theorem productGen_left (v : V) : productGen R P q (l v) = iL (ι R v) := by
  simp [productGen, leftGenerator_apply, linearLeft_tmul]

private theorem productGen_right (w : W) : productGen R P q (r w) = iR (ι P w) := by
  simp [productGen, rightGenerator_apply, linearRight_tmul]

omit [SMulCommClass A Aᵐᵒᵖ V] [SMulCommClass B Bᵐᵒᵖ W] in
private theorem map_fourBlocks_symm_crossing {H : Type*} [AddCommMonoid H] [Module k H]
    (evaluate : BalancedTensorProduct k C G G →ₗ[k] H)
    (crossing : ∀ v w, evaluate (tmul k C (r w) (l v)) = q • evaluate (tmul k C (l v) (r w)))
    (z : V ⊗[k] W) :
    evaluate ((D).symm ((0, 0), (z, 0))) = q • evaluate ((D).symm ((0, z), (0, 0))) := by
  let forwardBlock : V ⊗[k] W →ₗ[k] _ :=
    (D).symm.toLinearMap.comp ((LinearMap.inl k _ _).comp (LinearMap.inr k _ _))
  let reverseBlock : V ⊗[k] W →ₗ[k] _ :=
    (D).symm.toLinearMap.comp ((LinearMap.inr k _ _).comp (LinearMap.inl k _ _))
  have h : evaluate.comp reverseBlock = q • evaluate.comp forwardBlock := by
    apply TensorProduct.ext'
    intro v w
    simpa only [reverseBlock, forwardBlock, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.inl_apply, LinearMap.inr_apply, Prod.zero_eq_mk,
      fourBlocks_symm_right_left, fourBlocks_symm_left_right] using crossing v w
  simpa only [reverseBlock, forwardBlock, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.inl_apply, LinearMap.inr_apply, Prod.zero_eq_mk] using
    LinearMap.congr_fun h z

private theorem productGen_eval₂_crossing (v : V) (w : W) :
    eval₂ (productBase R P q) (productGen R P q) (productGen_smul R P q)
      (productGen_op_smul R P q) (tmul k C (r w) (l v)) =
    q • eval₂ (productBase R P q) (productGen R P q) (productGen_smul R P q)
      (productGen_op_smul R P q) (tmul k C (l v) (r w)) := by
  rw [eval₂_tmul, eval₂_tmul, productGen_left, productGen_right]
  exact lengthProduct_generator_mul R P q v w

private def toLengthProduct : RelativeQuadraticAlgebra Q →ₐ[k] Z := by
  apply lift Q (productBase R P q) (productGen R P q) (productGen_smul R P q)
    (productGen_op_smul R P q)
  apply (eval₂_productRelations_eq_zero_iff R P q _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [eval₂_fourBlocks_symm_left_left (productBase R P q) (productGen R P q)
      (productGen_smul R P q) (productGen_op_smul R P q) (base R) (ι R) (ι_smul R)
      (ι_op_smul R) iL (productGen_left R P q), eval₂_base_ι_eq_zero R hz, map_zero]
  · intro z hz
    rw [eval₂_fourBlocks_symm_right_right (productBase R P q) (productGen R P q)
      (productGen_smul R P q) (productGen_op_smul R P q) (base P) (ι P) (ι_smul P)
      (ι_op_smul P) iR (productGen_right R P q), eval₂_base_ι_eq_zero P hz, map_zero]
  · exact map_fourBlocks_symm_crossing q (eval₂ (productBase R P q) (productGen R P q)
      (productGen_smul R P q) (productGen_op_smul R P q)) (productGen_eval₂_crossing R P q)

private theorem to_base (c : C) :
    toLengthProduct R P q (base Q c) = productBase R P q c := by
  unfold toLengthProduct
  apply lift_base

private theorem to_gen (x : G) :
    toLengthProduct R P q (ι Q x) = productGen R P q x := by
  unfold toLengthProduct
  apply lift_ι

private theorem from_to_base (a : A) (b : B) :
    fromLengthProduct R P q (toLengthProduct R P q (base Q (a ⊗ₜ[k] b))) =
      base Q (a ⊗ₜ[k] b) := by
  rw [to_base, productBase_tmul, fromLengthProduct_tmul, includeLeftFactor_base,
    includeRightFactor_base, ← map_mul]
  simp [_root_.Algebra.TensorProduct.tmul_mul_tmul]

private theorem from_to_left (v : V) (b : B) :
    fromLengthProduct R P q (toLengthProduct R P q (ι Q (mkGen (v ⊗ₜ[k] b) 0))) =
      ι Q (mkGen (v ⊗ₜ[k] b) 0) := by
  rw [to_gen]
  simp only [productGen, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    generatorEquiv_mk, LinearMap.coprod_apply, map_zero, add_zero, linearLeft_tmul,
    fromLengthProduct_tmul, includeLeftFactor_ι, includeRightFactor_base, ← ι_op_smul,
    _root_.Algebra.TensorProduct.includeRight_apply, op_one_tmul_smul_leftGenerator]

private theorem from_to_right (a : A) (w : W) :
    fromLengthProduct R P q (toLengthProduct R P q (ι Q (mkGen 0 (a ⊗ₜ[k] w)))) =
      ι Q (mkGen 0 (a ⊗ₜ[k] w)) := by
  rw [to_gen]
  simp only [productGen, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    generatorEquiv_mk, LinearMap.coprod_apply, map_zero, zero_add, linearRight_tmul,
    fromLengthProduct_tmul, includeLeftFactor_base, includeRightFactor_ι, ← ι_smul,
    _root_.Algebra.TensorProduct.includeLeft_apply, tmul_one_smul_rightGenerator]

/-- The presentation with two pure relation families and the mixed crossing presents the
native tensor-length product, for arbitrary crossing parameter. -/
def presentationEquiv : RelativeQuadraticAlgebra Q ≃ₐ[k] Z := by
  apply AlgEquiv.ofAlgHom (toLengthProduct R P q) (fromLengthProduct R P q)
  · apply lengthProduct_hom_ext R P q
    · intro a
      simp [to_base, productBase_tmul]
    · intro v
      simp only [AlgHom.comp_apply, AlgHom.id_apply, BraidedTensorProduct.includeLeft_apply,
        fromLengthProduct_tmul, map_one, mul_one, includeLeftFactor_ι, to_gen, productGen_left]
    · intro b
      simp [to_base, productBase_tmul]
    · intro w
      simp only [AlgHom.comp_apply, AlgHom.id_apply, BraidedTensorProduct.includeRight_apply,
        fromLengthProduct_tmul, map_one, one_mul, includeRightFactor_ι, to_gen, productGen_right]
  · apply RelativeQuadraticAlgebra.hom_ext Q
    · intro c
      induction c using TensorProduct.inductionOn with
      | tmul a b => exact from_to_base R P q a b
      | add x y hx hy => simp only [map_add, hx, hy]
    · exact LinearMap.congr_fun (GeneratorModule.linearMap_ext k A B V W
        (f := ((fromLengthProduct R P q).comp (toLengthProduct R P q)).toLinearMap.comp (ι Q))
        (g := ι Q) (from_to_left R P q) (from_to_right R P q))

/-- The base tensor maps to the tensor of the two base classes. -/
@[simp] theorem presentationEquiv_base (a : A) (b : B) :
    presentationEquiv R P q (base Q (a ⊗ₜ[k] b)) = tp (base R a) (base P b) := by
  simp only [presentationEquiv, AlgEquiv.ofAlgHom_apply, to_base, productBase_tmul]

/-- A generator of the left summand maps to its generator class tensored with the right base. -/
@[simp] theorem presentationEquiv_left (v : V) (b : B) :
    presentationEquiv R P q (ι Q (mkGen (v ⊗ₜ[k] b) 0)) = tp (ι R v) (base P b) := by
  simp [presentationEquiv, to_gen, productGen, linearLeft_tmul]

/-- A generator of the right summand maps to the left base tensored with its generator class. -/
@[simp] theorem presentationEquiv_right (a : A) (w : W) :
    presentationEquiv R P q (ι Q (mkGen 0 (a ⊗ₜ[k] w))) = tp (base R a) (ι P w) := by
  simp [presentationEquiv, to_gen, productGen, linearRight_tmul]

/-- The inverse sends an elementary tensor to the ordered product of the two factor images. -/
@[simp] theorem presentationEquiv_symm_tmul (x : RelativeQuadraticAlgebra R)
    (y : RelativeQuadraticAlgebra P) :
    (presentationEquiv R P q).symm (tp x y) =
      includeLeftFactor R P q x * includeRightFactor R P q y := by
  simp only [presentationEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    fromLengthProduct_tmul]

/-- The presentation equivalence sends the left factor inclusion to the left tensor factor. -/
@[simp] theorem presentationEquiv_includeLeftFactor (x : RelativeQuadraticAlgebra R) :
    presentationEquiv R P q (includeLeftFactor R P q x) = tp x 1 := by
  apply (presentationEquiv R P q).symm.injective
  simp only [AlgEquiv.symm_apply_apply, presentationEquiv_symm_tmul, map_one, mul_one]

/-- The presentation equivalence sends the right factor inclusion to the right tensor factor. -/
@[simp] theorem presentationEquiv_includeRightFactor (y : RelativeQuadraticAlgebra P) :
    presentationEquiv R P q (includeRightFactor R P q y) = tp 1 y := by
  apply (presentationEquiv R P q).symm.injective
  simp only [AlgEquiv.symm_apply_apply, presentationEquiv_symm_tmul, map_one, one_mul]

/-- A left generator maps to its class in the left tensor factor. -/
@[simp] theorem presentationEquiv_leftGenerator (v : V) :
    presentationEquiv R P q (ι Q (l v)) = tp (ι R v) 1 := by
  simpa only [includeLeftFactor_ι] using
    presentationEquiv_includeLeftFactor R P q (ι R v)

/-- A right generator maps to its class in the right tensor factor. -/
@[simp] theorem presentationEquiv_rightGenerator (w : W) :
    presentationEquiv R P q (ι Q (r w)) = tp 1 (ι P w) := by
  simpa only [includeRightFactor_ι] using
    presentationEquiv_includeRightFactor R P q (ι P w)

/-- At parameter one the pure and mixed commutator relations present the ordinary product. -/
def ordinaryProductEquiv : RelativeQuadraticAlgebra (productRelations R P (1 : k)) ≃ₐ[k]
    RelativeQuadraticAlgebra R ⊗[k] RelativeQuadraticAlgebra P :=
  (presentationEquiv R P 1).trans (ordinaryLengthProductEquiv R P)

/-- The ordinary presentation sends a base tensor to the tensor of its base classes. -/
@[simp] theorem ordinaryProductEquiv_base (a : A) (b : B) :
    ordinaryProductEquiv R P (base (productRelations R P 1) (a ⊗ₜ[k] b)) =
      base R a ⊗ₜ[k] base P b := by
  simp [ordinaryProductEquiv]

/-- The ordinary presentation sends a left generator to its class tensored with the right base. -/
@[simp] theorem ordinaryProductEquiv_left (v : V) (b : B) :
    ordinaryProductEquiv R P (ι (productRelations R P 1) (mkGen (v ⊗ₜ[k] b) 0)) =
      ι R v ⊗ₜ[k] base P b := by
  simp [ordinaryProductEquiv]

/-- The ordinary presentation sends a right generator to the left base tensored with its class. -/
@[simp] theorem ordinaryProductEquiv_right (a : A) (w : W) :
    ordinaryProductEquiv R P (ι (productRelations R P 1) (mkGen 0 (a ⊗ₜ[k] w))) =
      base R a ⊗ₜ[k] ι P w := by
  simp [ordinaryProductEquiv]

/-- The ordinary presentation sends the left factor inclusion to the left tensor factor. -/
@[simp] theorem ordinaryProductEquiv_includeLeftFactor (x : RelativeQuadraticAlgebra R) :
    ordinaryProductEquiv R P (includeLeftFactor R P 1 x) = x ⊗ₜ[k] 1 := by
  simp [ordinaryProductEquiv]

/-- The ordinary presentation sends the right factor inclusion to the right tensor factor. -/
@[simp] theorem ordinaryProductEquiv_includeRightFactor (y : RelativeQuadraticAlgebra P) :
    ordinaryProductEquiv R P (includeRightFactor R P 1 y) = 1 ⊗ₜ[k] y := by
  simp [ordinaryProductEquiv]

/-- A left generator maps to its class in the left factor of the ordinary tensor product. -/
@[simp] theorem ordinaryProductEquiv_leftGenerator (v : V) :
    ordinaryProductEquiv R P (ι (productRelations R P 1) (l v)) = ι R v ⊗ₜ[k] 1 := by
  simp [ordinaryProductEquiv]

/-- A right generator maps to its class in the right factor of the ordinary tensor product. -/
@[simp] theorem ordinaryProductEquiv_rightGenerator (w : W) :
    ordinaryProductEquiv R P (ι (productRelations R P 1) (r w)) = 1 ⊗ₜ[k] ι P w := by
  simp [ordinaryProductEquiv]

/-- The ordinary inverse multiplies the two factor images in order. -/
@[simp] theorem ordinaryProductEquiv_symm_tmul (x : RelativeQuadraticAlgebra R)
    (y : RelativeQuadraticAlgebra P) :
    (ordinaryProductEquiv R P).symm (x ⊗ₜ[k] y) =
      includeLeftFactor R P 1 x * includeRightFactor R P 1 y := by
  simp [ordinaryProductEquiv]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
