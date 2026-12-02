/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LowOrder
public import TauCeti.Analysis.Holder.Product
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Products in bounded first-order Hölder spaces

Pointwise multiplication on `C1HolderSpace` satisfies the max-norm estimate
`C1HolderSpace.mul_norm_le`. For `α ≤ 1` this product agrees with the order-one
`CkHolderSpace` product under the equivalence of the two spaces; for `1 < α` all maps are constant.
-/

public section

open scoped NNReal

namespace TauCeti.C1HolderSpace

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]

/-- Right multiplication in a real normed ring commutes with real scalar multiplication. -/
local instance instIsScalarTower : IsScalarTower ℝ A A :=
  ⟨fun r a b ↦ map_real_smul (AddMonoidHom.mulRight b) (continuous_id.mul continuous_const) r a⟩

/-- Left multiplication in a real normed ring commutes with real scalar multiplication. -/
local instance instSMulCommClass : SMulCommClass ℝ A A :=
  ⟨fun r a b ↦
    (map_real_smul (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id) r b).symm⟩

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise multiplication on the bounded `C^{1,α}` space. -/
noncomputable instance instMul : Mul (C1HolderSpace α E A) :=
  ⟨fun f g ↦
    if hα : α ≤ 1 then
      CkHolderSpace.equivC1HolderSpace
        ((ContinuousLinearMap.mul ℝ A).compCkHolder₂ hα
          (CkHolderSpace.equivC1HolderSpace.symm f) (CkHolderSpace.equivC1HolderSpace.symm g))
    else const (f 0 * g 0)⟩

/-- Multiplication of bounded `C^{1,α}` maps is pointwise multiplication. -/
@[simp]
theorem mul_apply (f g : C1HolderSpace α E A) (x : E) : (f * g) x = f x * g x := by
  by_cases hα : α ≤ 1
  · simp only [HMul.hMul, Mul.mul, dite_eq_left hα, CkHolderSpace.equivC1HolderSpace_apply,
      ContinuousLinearMap.compCkHolder₂_apply, CkHolderSpace.coe_equivC1HolderSpace_symm,
      ContinuousLinearMap.mul_apply']
  · simp only [HMul.hMul, Mul.mul, dite_eq_right hα, const_apply]
    rw [f.apply_eq_apply_of_one_lt (lt_of_not_ge hα) x 0,
      g.apply_eq_apply_of_one_lt (lt_of_not_ge hα) x 0]

/-- The max norm of a product in `C1HolderSpace` is bounded by a universal constant times
the product of the max norms. -/
theorem mul_norm_le (f g : C1HolderSpace α E A) : ‖f * g‖ ≤ 64 * ‖f‖ * ‖g‖ := by
  by_cases hα : α ≤ 1
  · let e := CkHolderSpace.equivC1HolderSpace (α := α) (E := E) (F := A)
    let B := ContinuousLinearMap.mul ℝ A
    have hu (u : C1HolderSpace α E A) : ‖e.symm u‖ ≤ 2 * ‖u‖ := by
      simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using
        CkHolderSpace.norm_le_two_mul_norm_equivC1HolderSpace (e.symm u)
    have hmul : f * g = e (B.compCkHolder₂ hα (e.symm f) (e.symm g)) := by
      simp only [HMul.hMul, Mul.mul, dite_eq_left hα, e, B]
    have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ A
    have hC : ‖B.compCkHolder₂ hα (e.symm f) (e.symm g)‖ ≤
        16 * ‖B‖ * ‖e.symm f‖ * ‖e.symm g‖ := by
      convert B.norm_compCkHolder₂_apply_le hα (e.symm f) (e.symm g) using 1; norm_num
    rw [hmul]
    calc
      _ ≤ ‖B.compCkHolder₂ hα (e.symm f) (e.symm g)‖ :=
        CkHolderSpace.norm_equivC1HolderSpace_le _
      _ ≤ 16 * ‖B‖ * ‖e.symm f‖ * ‖e.symm g‖ := hC
      _ ≤ 16 * 1 * (2 * ‖f‖) * (2 * ‖g‖) := by gcongr <;> apply hu
      _ = 64 * ‖f‖ * ‖g‖ := by ring
  · have hv (u : C1HolderSpace α E A) : ‖u 0‖ ≤ ‖u‖ := by
      rw [← toBoundedContinuousFunction_apply]
      exact (u.toBoundedContinuousFunction.norm_coe_le_norm 0).trans
        u.norm_toBoundedContinuousFunction_le
    simp only [HMul.hMul, Mul.mul, dite_eq_right hα, norm_const]
    calc
      _ ≤ ‖f 0‖ * ‖g 0‖ := norm_mul_le _ _
      _ ≤ ‖f‖ * ‖g‖ := by gcongr <;> apply hv
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (norm_nonneg f) (by norm_num)) (norm_nonneg g)

end TauCeti.C1HolderSpace
