/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import TauCeti.LinearAlgebra.Dual.RightAction
import TauCeti.LinearAlgebra.Dual.Opposite.Basic

/-!
# Transfer of module duals over a noncommutative algebra

Postcomposition with `t : A →ₗ[k] k` identifies the left or right dual of an
`A`-module with its ground dual. For the left dual this requires bijectivity of
`x ↦ (a ↦ t (a * x))`. The right dual uses bijectivity of `x ↦ (a ↦ t (x * a))`.
A symmetric multiplication pairing makes the comparisons equivariant for the
actions on the duals. This gives a common target for the two duals of a bimodule.

These comparisons extend `LinearMap.dualTransferEquiv` and the corresponding case
of `LinearMap.homTransferEquiv` in `TauCeti.LinearAlgebra.Dual.Transfer` from
commutative to general algebras.
-/

public noncomputable section

open MulOpposite

namespace LinearMap

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  (t : A →ₗ[k] k)

section Left

variable (M : Type*) [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  (ht : Function.Bijective ((mul k A).compr₂ t).flip)

/-- The ground dual of a left module, expressed in terms of its algebra-valued dual.
No finiteness hypothesis on the module is required. -/
def leftDualTransferEquiv : (M →ₗ[A] A) ≃ₗ[k] (M →ₗ[k] k) := by
  -- The inverse sends `g` to the unique `u g` such that `t (a * u g m) = g (a • m)`.
  let e := LinearEquiv.ofBijective _ ht
  let u (g : M →ₗ[k] k) := e.symm.toLinearMap ∘ₗ
    (Algebra.lsmul k k M (A := A)).toLinearMap.flip.compr₂ g
  have hu (g : M →ₗ[k] k) (m : M) (a : A) : t (a * u g m) = g (a • m) := by
    calc
      _ = e (u g m) a := by simp [e]
      _ = _ := by simp [u]
  refine
    { toLinearMap := compRight k t ∘ₗ restrictScalarsₗ k A M A k
      invFun := fun g ↦
        { toFun := u g
          map_add' := map_add _
          map_smul' := fun a m ↦ e.injective (LinearMap.ext fun b ↦ ?_) }
      left_inv := fun f ↦ LinearMap.ext fun m ↦ e.injective (LinearMap.ext fun a ↦ ?_)
      right_inv := fun g ↦ LinearMap.ext fun m ↦ ?_ }
  · simp [e, ← mul_assoc, hu, mul_smul]
  · simp [e, hu]
  · simpa using hu g m 1

/-- Transfer is postcomposition with the functional. -/
@[simp]
theorem leftDualTransferEquiv_apply (f : M →ₗ[A] A) (m : M) :
    t.leftDualTransferEquiv M ht f m = t (f m) := (rfl)

/-- Evaluating the inverse against the multiplication pairing. -/
@[simp]
theorem apply_mul_leftDualTransferEquiv_symm (g : M →ₗ[k] k) (m : M) (a : A) :
    t (a * (t.leftDualTransferEquiv M ht).symm g m) = g (a • m) := by
  rw [← smul_eq_mul, ← map_smul, ← leftDualTransferEquiv_apply t M ht, LinearEquiv.apply_symm_apply]

/-- A symmetric functional intertwines right multiplication on values with
precomposition by left multiplication on the module. -/
theorem leftDualTransferEquiv_op_smul (hs : ∀ a b, t (a * b) = t (b * a))
    (a : A) (f : M →ₗ[A] A) :
    t.leftDualTransferEquiv M ht (op a • f) =
      TauCeti.linearMapOpAction k M k (op a) (t.leftDualTransferEquiv M ht f) := by
  ext m
  simp [hs (f m) a]

/-- The inverse comparison recovers the given functional on composition with `t`. -/
@[simp]
theorem apply_leftDualTransferEquiv_symm (g : M →ₗ[k] k) (m : M) :
    t ((t.leftDualTransferEquiv M ht).symm g m) = g m := by
  rw [← leftDualTransferEquiv_apply t M ht, LinearEquiv.apply_symm_apply]

end Left

section Right

variable (M : Type*) [AddCommMonoid M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  (ht : Function.Bijective ((mul k A).compr₂ t))

/-- The right module comparison, using the left module comparison over the opposite algebra. -/
def rightDualTransferEquiv : (M →ₗ[Aᵐᵒᵖ] A) ≃ₗ[k] (M →ₗ[k] k) := by
  let e := (opLinearEquiv k (M := A)).symm
  let u := t ∘ₗ e.toLinearMap
  -- Opposite multiplication reverses the arguments of the pairing.
  have hu : Function.Bijective ((mul k Aᵐᵒᵖ).compr₂ u).flip :=
    e.dualMap.bijective.comp (ht.comp e.bijective)
  refine
    { (TauCeti.opDualCodomainEquiv A M).toAddEquiv.trans
        (u.leftDualTransferEquiv M hu).toAddEquiv with
      map_smul' := ?_ }
  intro r f
  ext m
  simp [u, e]

/-- Transfer on the right dual is postcomposition with the functional. -/
@[simp]
theorem rightDualTransferEquiv_apply (f : M →ₗ[Aᵐᵒᵖ] A) (m : M) :
    t.rightDualTransferEquiv M ht f m = t (f m) := by
  simp [rightDualTransferEquiv, leftDualTransferEquiv]

/-- Evaluating the inverse against the multiplication pairing on the right. -/
@[simp]
theorem apply_rightDualTransferEquiv_symm_mul (g : M →ₗ[k] k) (m : M) (a : A) :
    t ((t.rightDualTransferEquiv M ht).symm g m * a) = g (op a • m) := by
  rw [← op_smul_eq_mul, ← map_smul, ← rightDualTransferEquiv_apply t M ht,
    LinearEquiv.apply_symm_apply]

/-- The right dual lift of a functional composes with `t` to the given functional. -/
@[simp]
theorem apply_rightDualTransferEquiv_symm (g : M →ₗ[k] k) (m : M) :
    t ((t.rightDualTransferEquiv M ht).symm g m) = g m := by
  rw [← rightDualTransferEquiv_apply t M ht, LinearEquiv.apply_symm_apply]

/-- Symmetry identifies left multiplication on values with precomposition by
right multiplication on the module. -/
theorem rightDualTransferEquiv_smul (hs : ∀ a b, t (a * b) = t (b * a))
    (a : A) (f : M →ₗ[Aᵐᵒᵖ] A) :
    t.rightDualTransferEquiv M ht (a • f) =
      TauCeti.linearMapRightAction k M k a (t.rightDualTransferEquiv M ht f) := by
  ext m
  simp [hs a (f m)]

end Right

end LinearMap
