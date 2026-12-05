/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic

/-!
# The universal property of the interior tensor product for bilinear maps

Let `E ⊗_B F` be the interior tensor product `TauCeti.InteriorTensorProduct E φ` of a right
Hilbert `B`-module `E` and a Hilbert `A`-module `F` with left action `φ`. A complex-bilinear map
`f : E →ₗ[ℂ] F →ₗ[ℂ] G` into a Banach space is *bounded in the interior tensor seminorm* with
constant `C` when `‖∑ f xᵢ yᵢ‖ ≤ C ‖∑ xᵢ ⊗ yᵢ‖_{E ⊗_B F}` for every element `∑ xᵢ ⊗ yᵢ` of the
algebraic tensor product. Such a map is automatically balanced, `f (x b) y = f x (φ b y)`, and it
extends uniquely to a continuous linear map `E ⊗_B F →L[ℂ] G` sending `x ⊗ y` to `f x y`, of norm
at most `C` when `0 ≤ C`. Conversely every continuous linear map out of `E ⊗_B F` arises this way
from its values on elementary tensors.

## Main declarations

* `TauCeti.InteriorTensorProduct.lift f C hf`: the continuous extension of a bilinear map bounded
  in the interior tensor seminorm, with `lift_tmul`, `lift_ofTensor`, `norm_lift_le` and the
  uniqueness statement `lift_unique`.
* `TauCeti.InteriorTensorProduct.map_op_smul_left_eq`: a bounded bilinear map is balanced.
* `TauCeti.InteriorTensorProduct.compTmul g`: the bilinear map `(x, y) ↦ g (x ⊗ y)` of a continuous
  linear map `g`, bounded with constant `‖g‖` (`norm_tensorProductLift_compTmul_le`), and the
  inverse correspondences `lift_compTmul` (`g` is recovered by `lift`) and `compTmul_lift`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti

namespace InteriorTensorProduct

open InteriorTensor

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **Bounded bilinear maps are balanced.** A complex-bilinear map `f` bounded in the interior
tensor seminorm satisfies `f (x b) y = f x (φ b y)`. -/
theorem map_op_smul_left_eq (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) (b : B) (x : E)
    (y : F) : f (op b • x) y = f x (φ b y) := by
  have h := hf ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y)
  simp only [map_sub, ofTensor_tmul, op_smul_tmul, sub_self, norm_zero, mul_zero,
    norm_le_zero_iff, TensorProduct.lift.tmul] at h
  exact sub_eq_zero.1 h

section Lift

variable [CompleteSpace G]

/-- **The universal property of the interior tensor product.** A complex-bilinear map
`f : E →ₗ[ℂ] F →ₗ[ℂ] G` into a Banach space with `‖∑ f xᵢ yᵢ‖ ≤ C ‖∑ xᵢ ⊗ yᵢ‖` extends to a
continuous linear map `E ⊗_B F →L[ℂ] G` sending `x ⊗ y` to `f x y`. -/
noncomputable def lift (f : E →ₗ[ℂ] F →ₗ[ℂ] G) (C : ℝ)
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) :
    InteriorTensorProduct E φ →L[ℂ] G :=
  liftCLM <|
    (TensorProduct.lift f ∘ₗ (Pre.linearEquivTensor E φ).toLinearMap).mkContinuous C fun p ↦ by
      simpa [norm_ofTensor] using hf p.toTensor

variable (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
  (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖)

/-- `TauCeti.InteriorTensorProduct.lift` on the algebraic tensor product. -/
@[simp] theorem lift_ofTensor (t : E ⊗[ℂ] F) :
    lift f C hf (ofTensor E φ t) = TensorProduct.lift f t := by
  simp [lift]

/-- `TauCeti.InteriorTensorProduct.lift` on elementary tensors: `x ⊗ y ↦ f x y`. -/
@[simp] theorem lift_tmul (x : E) (y : F) : lift f C hf (tmul E φ x y) = f x y := by
  rw [← ofTensor_tmul, lift_ofTensor, TensorProduct.lift.tmul]

/-- `TauCeti.InteriorTensorProduct.lift f C hf` is the only continuous linear map sending
`x ⊗ y` to `f x y`. -/
theorem lift_unique (g : InteriorTensorProduct E φ →L[ℂ] G)
    (hg : ∀ x y, g (tmul E φ x y) = f x y) : lift f C hf = g :=
  ext fun x y ↦ by rw [lift_tmul, hg]

/-- The extension has norm at most the bound `C`, provided `0 ≤ C`. -/
theorem norm_lift_le (hC : 0 ≤ C) : ‖lift f C hf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z ↦ ?_
  induction z using induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h t => simpa using hf t

end Lift

section CompTmul

/-- The bilinear map `(x, y) ↦ g (x ⊗ y)` of a continuous linear map out of `E ⊗_B F`. -/
noncomputable def compTmul (g : InteriorTensorProduct E φ →L[ℂ] G) : E →ₗ[ℂ] F →ₗ[ℂ] G :=
  (TensorProduct.mk ℂ E F).compr₂ (g.toLinearMap ∘ₗ ofTensor E φ)

@[simp] theorem compTmul_apply (g : InteriorTensorProduct E φ →L[ℂ] G) (x : E) (y : F) :
    compTmul g x y = g (tmul E φ x y) := by
  simp [compTmul]

/-- `TensorProduct.lift (compTmul g)` is `g` on the algebraic tensor product. -/
theorem tensorProductLift_compTmul_apply (g : InteriorTensorProduct E φ →L[ℂ] G)
    (t : E ⊗[ℂ] F) : TensorProduct.lift (compTmul g) t = g (ofTensor E φ t) :=
  LinearMap.congr_fun (TensorProduct.lift_mk_compr₂ (g.toLinearMap ∘ₗ ofTensor E φ)) t

/-- The bilinear map of a continuous linear map `g` is bounded with constant `‖g‖`. -/
theorem norm_tensorProductLift_compTmul_le (g : InteriorTensorProduct E φ →L[ℂ] G)
    (t : E ⊗[ℂ] F) : ‖TensorProduct.lift (compTmul g) t‖ ≤ ‖g‖ * ‖ofTensor E φ t‖ := by
  rw [tensorProductLift_compTmul_apply]
  exact g.le_opNorm _

/-- Every continuous linear map out of `E ⊗_B F` is the extension of its bilinear map. -/
@[simp] theorem lift_compTmul [CompleteSpace G] (g : InteriorTensorProduct E φ →L[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift (compTmul g) t‖ ≤ C * ‖ofTensor E φ t‖) :
    lift (compTmul g) C hf = g :=
  lift_unique _ _ g fun _ _ ↦ (compTmul_apply g _ _).symm

/-- Every bounded bilinear map is the bilinear map of its extension. -/
@[simp] theorem compTmul_lift [CompleteSpace G] (f : E →ₗ[ℂ] F →ₗ[ℂ] G) {C : ℝ}
    (hf : ∀ t : E ⊗[ℂ] F, ‖TensorProduct.lift f t‖ ≤ C * ‖ofTensor E φ t‖) :
    compTmul (lift f C hf) = f :=
  LinearMap.ext₂ fun x y ↦ by simp

end CompTmul

end InteriorTensorProduct

end TauCeti
