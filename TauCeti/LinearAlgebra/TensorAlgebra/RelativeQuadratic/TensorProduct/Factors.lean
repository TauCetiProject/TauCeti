/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Generators
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Braiding

/-!
# Factor maps into a quadratic tensor product presentation

The inclusions of the two quadratic algebras respect the pure relations.
Their generator images satisfy the prescribed crossing in the combined quotient.
This gives the algebra map from the tensor-length product.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct RelativeQuadraticAlgebra

variable {k A B V W : Type*}

local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W
local notation "iA" => (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[k] (A ⊗[k] B))
local notation "iB" => (_root_.Algebra.TensorProduct.includeRight : B →ₐ[k] (A ⊗[k] B))

variable [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "Q" => productRelations R P q

private theorem leftFactorGenerator_smul (a : A) (v : V) :
    ((ι Q).comp l) (a • v) = ((base Q).comp iA) a * ((ι Q).comp l) v := by
  simp only [AlgHom.comp_apply, LinearMap.comp_apply, leftGenerator_smul, ι_smul]

private theorem leftFactorGenerator_op_smul (a : A) (v : V) :
    ((ι Q).comp l) (op a • v) = ((ι Q).comp l) v * ((base Q).comp iA) a := by
  simp only [AlgHom.comp_apply, LinearMap.comp_apply, leftGenerator_op_smul, ι_op_smul]

private theorem eval₂_leftFactor_eq_zero (z : BalancedTensorProduct k A V V) (hz : z ∈ R) :
    eval₂ ((base Q).comp iA) ((ι Q).comp l)
      (leftFactorGenerator_smul R P q) (leftFactorGenerator_op_smul R P q) z = 0 := by
  simpa only [AlgHom.id_apply] using
    (eval₂_fourBlocks_symm_left_left (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)
      ((base Q).comp iA) ((ι Q).comp l)
      (leftFactorGenerator_smul R P q) (leftFactorGenerator_op_smul R P q)
      (AlgHom.id k _) (fun _ ↦ rfl) z).symm.trans
      (eval₂_base_ι_eq_zero Q (left_mem_productRelations R P q hz))

/-- The left quadratic quotient maps to the combined presentation by descending its base
and generator inclusions with `lift`. -/
def includeLeftFactor : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra Q :=
  lift R ((base Q).comp iA) ((ι Q).comp l)
    (leftFactorGenerator_smul R P q) (leftFactorGenerator_op_smul R P q)
    (eval₂_leftFactor_eq_zero R P q)

/-- The left factor sends each base element to its image in the product base. -/
@[simp] theorem includeLeftFactor_base (s : A) :
    includeLeftFactor R P q (base R s) = base Q (iA s) :=
  lift_base R _ _ _ _ _ s

/-- The left factor sends each generator to the left summand of the product generators. -/
@[simp] theorem includeLeftFactor_ι (v : V) :
    includeLeftFactor R P q (ι R v) = ι Q (l v) :=
  lift_ι R _ _ _ _ _ v

private theorem rightFactorGenerator_smul (b : B) (w : W) :
    ((ι Q).comp r) (b • w) = ((base Q).comp iB) b * ((ι Q).comp r) w := by
  simp only [AlgHom.comp_apply, LinearMap.comp_apply, rightGenerator_smul, ι_smul]

private theorem rightFactorGenerator_op_smul (b : B) (w : W) :
    ((ι Q).comp r) (op b • w) = ((ι Q).comp r) w * ((base Q).comp iB) b := by
  simp only [AlgHom.comp_apply, LinearMap.comp_apply, rightGenerator_op_smul, ι_op_smul]

private theorem eval₂_rightFactor_eq_zero (z : BalancedTensorProduct k B W W) (hz : z ∈ P) :
    eval₂ ((base Q).comp iB) ((ι Q).comp r)
      (rightFactorGenerator_smul R P q) (rightFactorGenerator_op_smul R P q) z = 0 := by
  simpa only [AlgHom.id_apply] using
    (eval₂_fourBlocks_symm_right_right (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)
      ((base Q).comp iB) ((ι Q).comp r)
      (rightFactorGenerator_smul R P q) (rightFactorGenerator_op_smul R P q)
      (AlgHom.id k _) (fun _ ↦ rfl) z).symm.trans
      (eval₂_base_ι_eq_zero Q (right_mem_productRelations R P q hz))

/-- The right quadratic quotient maps to the combined presentation by descending its base
and generator inclusions with `lift`. -/
def includeRightFactor : RelativeQuadraticAlgebra P →ₐ[k] RelativeQuadraticAlgebra Q :=
  lift P ((base Q).comp iB) ((ι Q).comp r)
    (rightFactorGenerator_smul R P q) (rightFactorGenerator_op_smul R P q)
    (eval₂_rightFactor_eq_zero R P q)

/-- The right factor sends each base element to its image in the product base. -/
@[simp] theorem includeRightFactor_base (s : B) :
    includeRightFactor R P q (base P s) = base Q (iB s) :=
  lift_base P _ _ _ _ _ s

/-- The right factor sends each generator to the right summand of the product generators. -/
@[simp] theorem includeRightFactor_ι (w : W) :
    includeRightFactor R P q (ι P w) = ι Q (r w) :=
  lift_ι P _ _ _ _ _ w

/-- The length-braided tensor product maps into the quotient by the pure and mixed relations. -/
def fromLengthProduct : lengthProduct R P q →ₐ[k] RelativeQuadraticAlgebra Q := by
  apply lengthProductLift R P q (includeLeftFactor R P q) (includeRightFactor R P q)
  · intro a b
    simp only [includeRightFactor_base, includeLeftFactor_base, ← map_mul]
    congr 1
    simp [_root_.Algebra.TensorProduct.tmul_mul_tmul]
  · intro a w
    simp only [includeLeftFactor_base, includeRightFactor_ι, ← ι_smul, ← ι_op_smul,
      _root_.Algebra.TensorProduct.includeLeft_apply, tmul_one_smul_rightGenerator,
      op_tmul_one_smul_rightGenerator]
  · intro v b
    simp only [includeRightFactor_base, includeLeftFactor_ι, ← ι_smul, ← ι_op_smul,
      _root_.Algebra.TensorProduct.includeRight_apply, one_tmul_smul_leftGenerator,
      op_one_tmul_smul_leftGenerator]
  · intro v w
    simpa only [includeLeftFactor_ι, includeRightFactor_ι] using generator_crossing R P q v w

/-- An elementary tensor maps to the ordered product of the factor images. -/
@[simp] theorem fromLengthProduct_tmul (x : RelativeQuadraticAlgebra R)
    (y : RelativeQuadraticAlgebra P) :
    fromLengthProduct R P q
      (BraidedTensorProduct.tmul (lengthPiece R) (lengthPiece P) (AddChar.natBichar q) x y) =
      includeLeftFactor R P q x * includeRightFactor R P q y := by
  unfold fromLengthProduct
  apply lengthProductLift_tmul

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
