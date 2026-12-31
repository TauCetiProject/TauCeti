/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.QSystem.Normalization
public import TauCeti.CategoryTheory.Dagger.QSystem.Standard
import TauCeti.Analysis.CStarAlgebra.Category.Trace

/-!
# The Q-system of a standard pairing

Let `X` and `Y` be dual objects of a C*-tensor category whose tensor unit has scalar endomorphisms,
let the pairing be standard, and let `d` be the intrinsic dimension of `X`. The monoid object
`X ⊗ Y`, with unit `coev` and multiplication `1 ⊗ ev ⊗ 1`, has `i†i = d` and `m m† = d`. Rescaled by
`√d` it is a standard Q-system, `m m† = 1` and `i†i = d ^ 2`, and rescaled by `(√d)⁻¹` it is in the
unit-isometric normalization, `i†i = 1` and `m m† = d ^ 2`. The number `d ^ 2` is the intrinsic
dimension of `X ⊗ Y`, by `CategoryTheory.ExactPairing.IsStandard.intrinsicDimension_tensor_eq_sq`.

## Main declarations

* `CategoryTheory.ExactPairing.IsStandard.isStandardQSystem_rescale`,
  `CategoryTheory.ExactPairing.IsStandard.isUnitIsometricQSystem_rescale_inv`: the two
  normalizations of the dagger Frobenius object `CategoryTheory.ExactPairing.daggerFrobenius`.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1, the example after Definition 3.2, for the dagger
  Frobenius object of a standard pairing, and Remark 3.10, for the normalizations.
* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, Corollary 3.10,
  for the dimension of a tensor product.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti TauCeti.CStarCategory
open scoped MonObj

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] {X Y : C} {P : ExactPairing X Y}

namespace IsStandard

/-- **The Q-system of a standard pairing.** Let `X` and `Y` have a standard pairing, with `X`
nonzero, in a C*-tensor category whose tensor unit has scalar endomorphisms. Then `X ⊗ Y`, rescaled
by the square root of the intrinsic dimension of `X`, is a standard Q-system. -/
theorem isStandardQSystem_rescale (hP : P.IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    (P.daggerFrobenius.rescale (sqrtIntrinsicDimensionUnit X)).IsStandardQSystem := by
  have : HasRightDual X := ⟨Y⟩
  have hd := intrinsicDimension_pos hX
  -- The object of the rescaled dagger Frobenius object is `X ⊗ Y`, by definition
  -- (`DaggerFrobenius.rescale_X` and `daggerFrobenius_X`).
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have h0 : intrinsicDimension (X ⊗ Y) = 0 := intrinsicDimension_eq_zero_of_isZero h
    rw [hP.intrinsicDimension_tensor_eq_sq] at h0
    exact hd.ne' (pow_eq_zero_iff two_ne_zero |>.1 h0)
  · rw [sqrtIntrinsicDimensionUnit_of_pos hd]
    exact DaggerFrobeniusObj.isQSystem_rescale_sqrt P.daggerFrobenius.X hd
      (P.dagger_monObj_mul_comp_monObj_mul_of_eq_smul (hP.dagger_evaluation_comp_evaluation hC))
  · exact (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff P.daggerFrobenius.X _).2
      hP.isStandard_exactPairing_monObj

/-- Let `X` and `Y` have a standard pairing, with `X` nonzero, in a C*-tensor category whose tensor
unit has scalar endomorphisms. Then `X ⊗ Y`, rescaled by the inverse square root of the intrinsic
dimension of `X`, is in the unit-isometric normalization. -/
theorem isUnitIsometricQSystem_rescale_inv (hP : P.IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hX : ¬IsZero X) :
    (P.daggerFrobenius.rescale (sqrtIntrinsicDimensionUnit X)⁻¹).IsUnitIsometricQSystem := by
  have : HasRightDual X := ⟨Y⟩
  have hd := intrinsicDimension_pos hX
  have hc : star (sqrtIntrinsicDimensionUnit X : ℂ) * (sqrtIntrinsicDimensionUnit X : ℂ) =
      intrinsicDimension X := by
    rw [sqrtIntrinsicDimensionUnit_of_pos hd, RCLike.star_ofRealSqrtUnit_mul_self,
      RCLike.ofReal_eq_complex_ofReal]
  -- The object of the rescaled dagger Frobenius object is `X ⊗ Y`, by definition
  -- (`DaggerFrobenius.rescale_X` and `daggerFrobenius_X`).
  have hXY : intrinsicDimension (P.daggerFrobenius.rescale (sqrtIntrinsicDimensionUnit X)⁻¹).X =
      intrinsicDimension X ^ 2 := hP.intrinsicDimension_tensor_eq_sq
  refine ⟨?_, ?_, ?_⟩
  · exact P.one_comp_dagger_one_daggerFrobenius_rescale_inv
      (hP.coevaluation_comp_dagger_coevaluation hC) hc
  · rw [hXY, Complex.ofReal_pow]
    exact P.dagger_mul_comp_mul_daggerFrobenius_rescale_inv
      (hP.dagger_evaluation_comp_evaluation hC) hc
  · exact (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff P.daggerFrobenius.X _).2
      hP.isStandard_exactPairing_monObj

end IsStandard

end CategoryTheory.ExactPairing
