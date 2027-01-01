/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.PiTensorProduct.SesquilinearForm
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic

/-!
# The standard Hermitian form on a tensor power

The tensor power `(𝕜ⁿ)^{⊗d}` over `𝕜 = ℝ` or `ℂ` carries the positive definite Hermitian form
`TauCeti.tensorPowerForm` for which the monomial basis is orthonormal; on pure tensors it is the
product of the standard Hermitian forms of the factors. It is **contravariant**: the adjoint of the
action of `g : GL n 𝕜` is the action of the conjugate transpose `star g`.

## Main definitions

* `TauCeti.tensorPowerForm`: the standard Hermitian form on `(𝕜ⁿ)^{⊗d}`.

## Main results

* `TauCeti.tensorPowerForm_tprod_tprod`: its value on pure tensors.
* `TauCeti.isSymm_tensorPowerForm`, `TauCeti.tensorPowerForm_apply_self_pos`: it is Hermitian and
  positive definite.
* `TauCeti.tensorPowerForm_tensorPowerRep_apply`: contravariance.
-/

public section

open Matrix Module
open scoped ComplexOrder TensorProduct

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (n d : ℕ)

/-- **The standard Hermitian form on a tensor power** `(𝕜ⁿ)^{⊗d}`: the product
`PiTensorProduct.sesqForm` of the standard Hermitian forms of the tensor factors. The monomial basis
`TauCeti.tensorPowerBasis` is orthonormal for it (`TauCeti.tensorPowerForm_apply`). -/
noncomputable def tensorPowerForm :
    (⨂[𝕜]^d (Fin n → 𝕜)) →ₗ⋆[𝕜] (⨂[𝕜]^d (Fin n → 𝕜)) →ₗ[𝕜] 𝕜 :=
  PiTensorProduct.sesqForm fun _ ↦
    Matrix.toLinearMap₂'Aux (starRingEnd 𝕜) (RingHom.id 𝕜) 1

variable {n d}

/-- The standard Hermitian form on `𝕜ⁿ` is positive definite. -/
private theorem isPosDef_toLinearMap₂'Aux_one : (Matrix.toLinearMap₂'Aux (starRingEnd 𝕜)
    (RingHom.id 𝕜) (1 : Matrix (Fin n) (Fin n) 𝕜)).IsPosDef where
  isSymm := ⟨fun x y ↦ by simp [toLinearMap₂'Aux_star_apply, dotProduct, mul_comm]⟩
  re_apply_self_pos v hv := by
    rw [toLinearMap₂'Aux_star_apply, one_mulVec]
    exact (RCLike.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)).1

/-- On pure tensors, the standard Hermitian form of a tensor power is the product of the standard
Hermitian forms of the factors. -/
@[simp]
theorem tensorPowerForm_tprod_tprod (x y : Fin d → Fin n → 𝕜) :
    tensorPowerForm n d (PiTensorProduct.tprod 𝕜 x) (PiTensorProduct.tprod 𝕜 y) =
      ∏ i, star (x i) ⬝ᵥ y i := by
  simp only [tensorPowerForm, PiTensorProduct.sesqForm_tprod_tprod, toLinearMap₂'Aux_star_apply,
    one_mulVec]

/-- The value of the standard Hermitian form in the coordinates of the monomial basis. -/
theorem tensorPowerForm_apply (x y : ⨂[𝕜]^d (Fin n → 𝕜)) :
    tensorPowerForm n d x y =
      ∑ w, star ((tensorPowerBasis 𝕜 n d).repr x w) * (tensorPowerBasis 𝕜 n d).repr y w := by
  have h (u v) : tensorPowerForm n d (tensorPowerBasis 𝕜 n d u) (tensorPowerBasis 𝕜 n d v) =
      if u = v then 1 else 0 := by
    simp [Pi.single_apply, Fintype.prod_ite_zero, funext_iff, eq_comm]
  conv_lhs => rw [← (tensorPowerBasis 𝕜 n d).sum_repr x, ← (tensorPowerBasis 𝕜 n d).sum_repr y]
  simp [-Basis.sum_repr, -tensorPowerBasis_apply, h, mul_comm]

/-- The standard form of a tensor power is Hermitian. -/
theorem isSymm_tensorPowerForm : (tensorPowerForm (𝕜 := 𝕜) n d).IsSymm :=
  PiTensorProduct.isSymm_sesqForm fun _ ↦ isPosDef_toLinearMap₂'Aux_one.isSymm

/-- The standard form of a tensor power is positive definite. -/
theorem tensorPowerForm_apply_self_pos {x : ⨂[𝕜]^d (Fin n → 𝕜)} (hx : x ≠ 0) :
    0 < tensorPowerForm n d x x := by
  have := isPosDef_toLinearMap₂'Aux_one (𝕜 := 𝕜) (n := n)
  have h : (tensorPowerForm (𝕜 := 𝕜) n d).IsPosDef := by rw [tensorPowerForm]; infer_instance
  exact RCLike.pos_iff.2 ⟨h.re_apply_self_pos x hx,
    RCLike.conj_eq_iff_im.1 (isSymm_tensorPowerForm.eq x x)⟩

/-- **Contravariance of the standard form.** The adjoint of the action of `g` on a tensor power is
the action of the conjugate transpose `star g`. -/
theorem tensorPowerForm_tensorPowerRep_apply (g : GL (Fin n) 𝕜) (x y : ⨂[𝕜]^d (Fin n → 𝕜)) :
    tensorPowerForm n d (tensorPowerRep 𝕜 n d g x) y =
      tensorPowerForm n d x (tensorPowerRep 𝕜 n d (star g) y) := by
  have h : (tensorPowerForm n d).comp (tensorPowerRep 𝕜 n d g) =
      (tensorPowerForm n d).compl₂ (tensorPowerRep 𝕜 n d (star g)) := by
    refine (tensorPowerBasis 𝕜 n d).ext fun u ↦ (tensorPowerBasis 𝕜 n d).ext fun v ↦ ?_
    simp [Representation.tensorPower_apply, PiTensorProduct.map_tprod, star_eq_conjTranspose,
      Units.coe_star]
  exact LinearMap.congr_fun₂ h x y

end TauCeti
