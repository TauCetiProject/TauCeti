/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Conjugation by an exponential is the exponential of the commutator

Let `𝔸` be a complete real normed algebra and `x ∈ 𝔸`. The **commutator operator**
`ad x = L_x - R_x`, `y ↦ x * y - y * x`, is the difference of the commuting left and right
multiplications by `x`. Its operator exponential is conjugation by `exp x`:

`exp (ad x) y = exp x * y * exp (-x)`

(`NormedSpace.exp_mul_sub_flip_mul_apply`). Indeed `L_x` and `R_x` commute, so
`exp (L_x - R_x) = exp (L_x) * exp (-R_x)`, and `x ↦ L_x` is a continuous ring homomorphism, so
`exp (L_x) = L_(exp x)`, while `x ↦ R_x` is one on the opposite algebra, so
`exp (-R_x) = R_(exp (-x))`. This is the identity `Ad (exp x) = exp (ad x)` of a linear Lie group,
written in the ambient algebra. Expanding the operator exponential gives the series

`exp x * y * exp (-x) = ∑ₙ (n!)⁻¹ • (ad x)ⁿ y`

(`NormedSpace.hasSum_iterate_mul_sub_mul`), a statement about the topology of `𝔸` only, which
applies in any closed subspace stable under `ad x`.

## Main results

* `NormedSpace.exp_mul_sub_flip_mul_apply`: `exp (L_x - R_x) y = exp x * y * exp (-x)`.
* `NormedSpace.hasSum_iterate_mul_sub_mul`: the series of `(n!)⁻¹ • (ad x)ⁿ y` sums to
  `exp x * y * exp (-x)`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Proposition 3.35 (`Ad (e^X) = e^(ad X)` for matrices).
-/

public section

noncomputable section

open scoped Nat

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- **Conjugation by `exp x` is the exponential of the commutator operator**: for the left and
right multiplications `L_x` and `R_x` of a complete real normed algebra,
`exp (L_x - R_x) y = exp x * y * exp (-x)`. -/
theorem exp_mul_sub_flip_mul_apply (x y : 𝔸) :
    exp (ContinuousLinearMap.mul ℝ 𝔸 x - (ContinuousLinearMap.mul ℝ 𝔸).flip x) y =
      exp x * y * exp (-x) := by
  -- left multiplication is a continuous ring homomorphism, and right multiplication is one on
  -- the opposite algebra, so both commute with the exponential
  let L : 𝔸 →+* (𝔸 →L[ℝ] 𝔸) :=
    { toFun := ContinuousLinearMap.mul ℝ 𝔸
      map_one' := ContinuousLinearMap.ext one_mul
      map_mul' := fun a b ↦ ContinuousLinearMap.ext (mul_assoc a b)
      map_zero' := map_zero _
      map_add' := map_add _ }
  let R : 𝔸ᵐᵒᵖ →+* (𝔸 →L[ℝ] 𝔸) :=
    { toFun := fun a ↦ (ContinuousLinearMap.mul ℝ 𝔸).flip a.unop
      map_one' := ContinuousLinearMap.ext mul_one
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun z ↦ (mul_assoc z b.unop a.unop).symm
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  -- `L_x` and `R_(-x)` commute, by associativity
  have hc : Commute (L x) (R (MulOpposite.op (-x))) :=
    ContinuousLinearMap.ext fun z ↦ (mul_assoc x z (-x)).symm
  have hL : exp (L x) = L (exp x) := (map_exp L (ContinuousLinearMap.mul ℝ 𝔸).continuous x).symm
  have hR : exp (R (MulOpposite.op (-x))) = R (MulOpposite.op (exp (-x))) := by
    rw [← exp_op, map_exp R
      ((ContinuousLinearMap.mul ℝ 𝔸).flip.continuous.comp MulOpposite.continuous_unop)]
  have hsub : ContinuousLinearMap.mul ℝ 𝔸 x - (ContinuousLinearMap.mul ℝ 𝔸).flip x =
      L x + R (MulOpposite.op (-x)) := by
    ext z
    simp [L, R, sub_eq_add_neg]
  rw [hsub, exp_add_of_commute hc, hL, hR]
  simp [L, R, mul_assoc]

/-- **The adjoint series**: `exp x * y * exp (-x)` is the sum of the series
`∑ₙ (n!)⁻¹ • (ad x)ⁿ y`, where `ad x` is the commutator operator `z ↦ x * z - z * x`. -/
theorem hasSum_iterate_mul_sub_mul (x y : 𝔸) :
    HasSum (fun n ↦ (n !⁻¹ : ℝ) • (fun z ↦ x * z - z * x)^[n] y) (exp x * y * exp (-x)) := by
  set T := ContinuousLinearMap.mul ℝ 𝔸 x - (ContinuousLinearMap.mul ℝ 𝔸).flip x
  have hT : ⇑T = fun z ↦ x * z - z * x := by
    ext z
    simp [T]
  have h := (ContinuousLinearMap.apply ℝ 𝔸 y).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) T)
  rw [ContinuousLinearMap.apply_apply, exp_mul_sub_flip_mul_apply] at h
  convert h using 2 with n
  rw [ContinuousLinearMap.apply_apply, smul_apply, FunLike.coe_pow_eq_iterate, hT]

end NormedSpace
