/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LowOrder
public import TauCeti.Analysis.Holder.Product
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Bilinear products of bounded first-order Hölder maps

`ContinuousLinearMap.compC1Holder₂` transports `ContinuousLinearMap.compCkHolder₂` to the
bounded `C^{1,α}` space `C1HolderSpace` (max norm) for `α ≤ 1`. For `1 < α` all maps are constant.
The lifted bilinear map satisfies `ContinuousLinearMap.norm_compC1Holder₂_le` and has
derivative `ContinuousLinearMap.fderiv_compC1Holder₂`.
Pointwise multiplication gives `C1HolderSpace` a nonunital ring structure compatible with
real scaling, with Leibniz rule `C1HolderSpace.fderiv_mul` and bound `C1HolderSpace.norm_mul_le`.
-/

public section

open scoped NNReal
open TauCeti

namespace ContinuousLinearMap

variable {α : ℝ≥0} {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private noncomputable def c1HolderBilinear (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) : C1HolderSpace α E H :=
  if hα : α ≤ 1 then
    CkHolderSpace.equivC1HolderSpace
      (B.compCkHolder₂ hα (CkHolderSpace.equivC1HolderSpace.symm f)
        (CkHolderSpace.equivC1HolderSpace.symm g))
  else C1HolderSpace.const (B (f 0) (g 0))

private theorem c1HolderBilinear_apply (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) (x : E) :
    c1HolderBilinear B f g x = B (f x) (g x) := by
  rcases le_or_gt α 1 with hα | hα
  · rw [c1HolderBilinear, dite_eq_left hα]
    simp only [CkHolderSpace.equivC1HolderSpace_apply, compCkHolder₂_apply,
      CkHolderSpace.coe_equivC1HolderSpace_symm]
  · rw [c1HolderBilinear, dite_eq_right hα.not_ge, C1HolderSpace.const_apply,
      f.apply_eq_apply_of_one_lt hα x 0, g.apply_eq_apply_of_one_lt hα x 0]

private theorem norm_c1HolderBilinear_le (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) :
    ‖c1HolderBilinear B f g‖ ≤ 64 * ‖B‖ * ‖f‖ * ‖g‖ := by
  rcases le_or_gt α 1 with hα | hα
  · let f₁ := CkHolderSpace.equivC1HolderSpace.symm f
    let g₁ := CkHolderSpace.equivC1HolderSpace.symm g
    rw [c1HolderBilinear, dite_eq_left hα]
    calc
      _ ≤ ‖B.compCkHolder₂ hα f₁ g₁‖ := CkHolderSpace.norm_equivC1HolderSpace_le _
      _ ≤ 16 * ‖B‖ * ‖f₁‖ * ‖g₁‖ :=
        (B.norm_compCkHolder₂_apply_le hα f₁ g₁).trans_eq (by norm_num)
      _ ≤ 16 * ‖B‖ * (2 * ‖f‖) * (2 * ‖g‖) := by
        gcongr
        · simpa only [f₁, ContinuousLinearEquiv.apply_symm_apply] using
            CkHolderSpace.norm_le_two_mul_norm_equivC1HolderSpace f₁
        · simpa only [g₁, ContinuousLinearEquiv.apply_symm_apply] using
            CkHolderSpace.norm_le_two_mul_norm_equivC1HolderSpace g₁
      _ = _ := by ring
  · rw [c1HolderBilinear, dite_eq_right hα.not_ge, C1HolderSpace.norm_const]
    calc
      _ ≤ ‖B‖ * ‖f 0‖ * ‖g 0‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by gcongr <;> apply C1HolderSpace.norm_apply_le
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (norm_nonneg B) (by norm_num)

private noncomputable def c1HolderBilinearLinear (B : F →L[ℝ] G →L[ℝ] H) :
    C1HolderSpace α E F →ₗ[ℝ] C1HolderSpace α E G →ₗ[ℝ] C1HolderSpace α E H :=
  LinearMap.mk₂ ℝ (c1HolderBilinear B)
    (fun f₁ f₂ g ↦ C1HolderSpace.ext fun x ↦ by
      simp only [c1HolderBilinear_apply, C1HolderSpace.add_apply, map_add, add_apply])
    (fun c f g ↦ C1HolderSpace.ext fun x ↦ by
      simp only [c1HolderBilinear_apply, C1HolderSpace.smul_apply, map_smul, smul_apply])
    (fun f g₁ g₂ ↦ C1HolderSpace.ext fun x ↦ by
      simp only [c1HolderBilinear_apply, C1HolderSpace.add_apply, map_add])
    (fun c f g ↦ C1HolderSpace.ext fun x ↦ by
      simp only [c1HolderBilinear_apply, C1HolderSpace.smul_apply, map_smul])

/-- Pointwise application of a continuous bilinear map, bundled as a continuous bilinear
map on bounded `C^{1,α}` spaces. -/
noncomputable def compC1Holder₂ (B : F →L[ℝ] G →L[ℝ] H) :
    C1HolderSpace α E F →L[ℝ] C1HolderSpace α E G →L[ℝ] C1HolderSpace α E H :=
  (c1HolderBilinearLinear B).mkContinuous₂ (64 * ‖B‖) (norm_c1HolderBilinear_le B)

/-- The lifted bilinear map has operator norm at most `64 * ‖B‖` in the max norms. -/
theorem norm_compC1Holder₂_le (B : F →L[ℝ] G →L[ℝ] H) :
    ‖B.compC1Holder₂ (α := α) (E := E)‖ ≤ 64 * ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- For `α ≤ 1`, the bilinear operation is transported from the order-one sum-norm space. -/
theorem compC1Holder₂_eq_of_le_one (B : F →L[ℝ] G →L[ℝ] H) (hα : α ≤ 1)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) :
    B.compC1Holder₂ f g = CkHolderSpace.equivC1HolderSpace
      (B.compCkHolder₂ hα (CkHolderSpace.equivC1HolderSpace.symm f)
        (CkHolderSpace.equivC1HolderSpace.symm g)) :=
  dite_eq_left hα

/-- For `1 < α`, the bilinear operation returns the constant determined by evaluation at zero. -/
theorem compC1Holder₂_eq_const_of_one_lt (B : F →L[ℝ] G →L[ℝ] H) (hα : 1 < α)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) :
    B.compC1Holder₂ f g = C1HolderSpace.const (B (f 0) (g 0)) :=
  dite_eq_right hα.not_ge

/-- The bilinear operation on bounded `C^{1,α}` maps is pointwise. -/
@[simp]
theorem compC1Holder₂_apply (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) (x : E) :
    B.compC1Holder₂ f g x = B (f x) (g x) :=
  c1HolderBilinear_apply B f g x

/-- Coercion of a bilinear operation to functions is pointwise. -/
@[simp]
theorem coe_compC1Holder₂ (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) :
    ⇑(B.compC1Holder₂ f g) = fun x ↦ B (f x) (g x) := funext (B.compC1Holder₂_apply f g)

/-- The derivative of the pointwise bilinear operation is the sum of the derivatives
in the two slots. -/
@[simp]
theorem fderiv_compC1Holder₂ (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) (x : E) :
    (B.compC1Holder₂ f g).fderiv x = (B (f x)).comp (g.fderiv x) +
      (B.flip (g x)).comp (f.fderiv x) := by
  rw [← C1HolderSpace.fderiv_eq (B.compC1Holder₂ f g) x, B.coe_compC1Holder₂]
  exact (B.hasFDerivAt_of_bilinear (f.hasFDerivAt x) (g.hasFDerivAt x)).fderiv

/-- The max norm of a pointwise bilinear product is bounded in terms of the operator norm
and the max norms of the two inputs. -/
theorem norm_compC1Holder₂_apply_le (B : F →L[ℝ] G →L[ℝ] H)
    (f : C1HolderSpace α E F) (g : C1HolderSpace α E G) :
    ‖B.compC1Holder₂ f g‖ ≤ 64 * ‖B‖ * ‖f‖ * ‖g‖ :=
  (B.compC1Holder₂.le_opNorm₂ f g).trans (by gcongr; exact B.norm_compC1Holder₂_le)

end ContinuousLinearMap

namespace TauCeti.C1HolderSpace

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
  {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] NonUnitalNonAssocRing.isScalarTower_real
  NonUnitalNonAssocRing.smulCommClass_real

/-- Pointwise multiplication on the bounded `C^{1,α}` space. -/
noncomputable instance instMul : Mul (C1HolderSpace α E A) :=
  ⟨fun f g ↦ (ContinuousLinearMap.mul ℝ A).compC1Holder₂ f g⟩

/-- Multiplication of bounded `C^{1,α}` maps is pointwise multiplication. -/
@[simp]
theorem mul_apply (f g : C1HolderSpace α E A) (x : E) : (f * g) x = f x * g x :=
  (ContinuousLinearMap.mul ℝ A).compC1Holder₂_apply f g x

/-- Coercion of a product of bounded `C^{1,α}` maps is pointwise multiplication. -/
@[simp]
theorem coe_mul (f g : C1HolderSpace α E A) : ⇑(f * g) = ⇑f * ⇑g :=
  funext (mul_apply f g)

/-- Forgetting the derivative of a product gives the product of the underlying bounded maps. -/
@[simp]
theorem toBoundedContinuousFunction_mul (f g : C1HolderSpace α E A) :
    (f * g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction * g.toBoundedContinuousFunction := by
  ext x
  simp only [toBoundedContinuousFunction_apply, _root_.mul_apply, mul_apply]

/-- Pointwise multiplication and the existing addition form a nonunital ring. -/
noncomputable instance : NonUnitalRing (C1HolderSpace α E A) where
  __ := (inferInstance : AddCommGroup (C1HolderSpace α E A))
  mul_assoc f g h := ext fun x ↦ by simp only [mul_apply, mul_assoc]
  left_distrib f g h := ext fun x ↦ by simp only [mul_apply, add_apply, mul_add]
  right_distrib f g h := ext fun x ↦ by simp only [mul_apply, add_apply, add_mul]
  zero_mul f := ext fun x ↦ by simp only [mul_apply, zero_apply, zero_mul]
  mul_zero f := ext fun x ↦ by simp only [mul_apply, zero_apply, mul_zero]

/-- Real scaling can be pulled out of the first factor of a pointwise product. -/
instance : IsScalarTower ℝ (C1HolderSpace α E A) (C1HolderSpace α E A) where
  smul_assoc c f g := ext fun x ↦ by simp only [smul_eq_mul, mul_apply, smul_apply, smul_mul_assoc]

/-- Real scaling commutes with pointwise left multiplication. -/
instance : SMulCommClass ℝ (C1HolderSpace α E A) (C1HolderSpace α E A) where
  smul_comm c f g := ext fun x ↦ by simp only [smul_eq_mul, mul_apply, smul_apply, mul_smul_comm]

/-- The derivative of a product of bounded `C^{1,α}` maps satisfies the Leibniz rule. -/
@[simp]
theorem fderiv_mul (f g : C1HolderSpace α E A) (x : E) :
    fderiv (f * g) x = (ContinuousLinearMap.mul ℝ A (f x)).comp (fderiv g x) +
      ((ContinuousLinearMap.mul ℝ A).flip (g x)).comp (fderiv f x) := by
  have hcoe : (⇑(f * g) : E → A) = ⇑((ContinuousLinearMap.mul ℝ A).compC1Holder₂ f g) := by
    rw [coe_mul, ContinuousLinearMap.coe_compC1Holder₂]
    funext y
    exact (ContinuousLinearMap.mul_apply' ℝ A (f y) (g y)).symm
  rw [← C1HolderSpace.fderiv_eq (f * g) x, hcoe, C1HolderSpace.fderiv_eq]
  exact (ContinuousLinearMap.mul ℝ A).fderiv_compC1Holder₂ f g x

/-- The max norm of a product of bounded `C^{1,α}` maps is bounded by a universal constant
times the product of the input norms. -/
theorem norm_mul_le (f g : C1HolderSpace α E A) : ‖f * g‖ ≤ 64 * ‖f‖ * ‖g‖ := by
  calc
    ‖f * g‖ ≤ 64 * ‖ContinuousLinearMap.mul ℝ A‖ * ‖f‖ * ‖g‖ :=
      (ContinuousLinearMap.mul ℝ A).norm_compC1Holder₂_apply_le f g
    _ ≤ 64 * 1 * ‖f‖ * ‖g‖ := by gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ A
    _ = _ := by rw [mul_one]

end TauCeti.C1HolderSpace
