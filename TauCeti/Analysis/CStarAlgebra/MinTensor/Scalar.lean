/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.Hom

/-!
# The minimal tensor product with `ℂ`

The minimal tensor product with `ℂ` on either side is isometrically the other factor: the maps
`TauCeti.MinTensorProduct.lidCLM : ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`, and
`TauCeti.MinTensorProduct.ridCLM : A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`, are isometric
(`TauCeti.MinTensorProduct.norm_lidCLM`, `TauCeti.MinTensorProduct.norm_ridCLM`), since every
element of `ℂ ⊗[ℂ] B` is an elementary tensor `1 ⊗ b` and the minimal norm is a cross norm. The
map `ridCLM` is `lidCLM` after the flip `A ⊗min ℂ ≃ ℂ ⊗min A`.

## Main declarations

* `TauCeti.MinTensorProduct.lidCLM`, `TauCeti.MinTensorProduct.ridCLM`: the scalar factors.

## Main statements

* `TauCeti.MinTensorProduct.norm_lidCLM`, `TauCeti.MinTensorProduct.norm_ridCLM`: isometry.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every element of `ℂ ⊗[ℂ] B` is `1 ⊗ b`, so its minimal norm is the norm of `b`. -/
private theorem norm_lid_eq (x : ℂ ⊗[ℂ] B) :
    ‖TensorProduct.lid ℂ B x‖ = minCStarTensorNorm ℂ B x := by
  have hx : x = 1 ⊗ₜ TensorProduct.lid ℂ B x := by
    induction x using TensorProduct.inductionOn with
    | tmul z b => rw [TensorProduct.lid_tmul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, ← hx, ← hy]
  conv_rhs => rw [hx]
  rw [minCStarTensorNorm_apply, minTensorNorm_tmul, norm_one, one_mul]

variable (B) in
/-- The map `ℂ ⊗min B → B`, `z ⊗ b ↦ z • b`; it is isometric
(`TauCeti.MinTensorProduct.norm_lidCLM`). -/
def lidCLM : MinTensorProduct ℂ B →L[ℂ] B :=
  extendLinear _ (TensorProduct.lid ℂ B).toLinearMap

/-- On `ℂ ⊗[ℂ] B`, `lidCLM` is `TensorProduct.lid`. -/
@[simp]
theorem lidCLM_of (x : ℂ ⊗[ℂ] B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) x) = TensorProduct.lid ℂ B x :=
  extendLinear_of (c := 1) (fun x ↦ by simp [norm_lid_eq]) x

/-- `lidCLM` sends `z ⊗ b` to `z • b`. -/
theorem lidCLM_of_tmul (z : ℂ) (b : B) :
    lidCLM B (of (minCStarTensorNorm ℂ B) (z ⊗ₜ b)) = z • b := by
  rw [lidCLM_of, TensorProduct.lid_tmul]

/-- `ℂ ⊗min B → B` is isometric. -/
@[simp]
theorem norm_lidCLM (u : MinTensorProduct ℂ B) : ‖lidCLM B u‖ = ‖u‖ := by
  induction u using CStarTensorProduct.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (lidCLM B).continuous) continuous_norm
  | ih x => rw [lidCLM_of, norm_of, norm_lid_eq]

/-- `lidCLM` is a contraction. -/
theorem norm_lidCLM_le : ‖lidCLM B‖ ≤ 1 :=
  (lidCLM B).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_lidCLM, one_mul]

variable (A) in
/-- The map `A ⊗min ℂ → A`, `a ⊗ z ↦ z • a`: `TauCeti.MinTensorProduct.lidCLM` after the flip
`A ⊗min ℂ → ℂ ⊗min A`. It is isometric (`TauCeti.MinTensorProduct.norm_ridCLM`). -/
def ridCLM : MinTensorProduct A ℂ →L[ℂ] A :=
  (lidCLM A).comp (commHom (minCStarTensorNorm_comm (A := A) (B := ℂ))).toContinuousLinearMap

/-- On `A ⊗[ℂ] ℂ`, `ridCLM` is `TensorProduct.rid`. -/
@[simp]
theorem ridCLM_of (x : A ⊗[ℂ] ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) x) = TensorProduct.rid ℂ A x := by
  simp [ridCLM]

/-- `ridCLM` sends `a ⊗ z` to `z • a`. -/
theorem ridCLM_of_tmul (a : A) (z : ℂ) :
    ridCLM A (of (minCStarTensorNorm A ℂ) (a ⊗ₜ z)) = z • a := by
  rw [ridCLM_of, TensorProduct.rid_tmul]

/-- `A ⊗min ℂ → A` is isometric. -/
@[simp]
theorem norm_ridCLM (u : MinTensorProduct A ℂ) : ‖ridCLM A u‖ = ‖u‖ := by
  simp [ridCLM]

/-- `ridCLM` is a contraction. -/
theorem norm_ridCLM_le : ‖ridCLM A‖ ≤ 1 :=
  (ridCLM A).opNorm_le_bound zero_le_one fun u ↦ by rw [norm_ridCLM, one_mul]

end MinTensorProduct

end TauCeti
