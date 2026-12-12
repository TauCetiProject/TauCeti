/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products and universe lifts

This file compares the tensor product of two lifted modules with the original tensor product.
The target is regarded as a module over the lifted scalar ring through Mathlib's native `ULift`
scalar restriction.

## Main results

* `TauCeti.tensorProductULiftEquiv`: lower both factors of a tensor product through `ULift.down`.
* `TauCeti.tensorProductULiftEquiv_tmul`: evaluation on a pure tensor.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe uS uM uN uLift

variable {S : Type uS} {M : Type uM} {N : Type uN}
  [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]

local instance liftDownUpPair : RingHomInvPair
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).symm.toRingHom := by
  constructor <;> rfl

local instance liftUpDownPair : RingHomInvPair
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).symm.toRingHom
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom := by
  constructor <;> rfl

/-- The native lowering equivalence viewed as a semilinear equivalence. -/
private noncomputable def uliftSemilinearEquiv {P : Type*} [AddCommMonoid P] [Module S P] :
    ULift.{uLift} P ≃ₛₗ[(ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom] P where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- Lower both lifted tensor factors through the native semilinear tensor congruence. -/
noncomputable def tensorProductULiftEquiv :
    ULift.{uLift} M ⊗[ULift.{uLift} S] ULift.{uLift} N ≃ₗ[ULift.{uLift} S] M ⊗[S] N := by
  let e := TensorProduct.congr
    (uliftSemilinearEquiv (S := S) (P := M))
    (uliftSemilinearEquiv (S := S) (P := N))
  exact { e.toAddEquiv with map_smul' := fun r x ↦ e.map_smul' r x }

/-- Lowering the tensor lift sends a pure tensor to the tensor of the lowered factors. -/
@[simp]
theorem tensorProductULiftEquiv_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    tensorProductULiftEquiv.{uS, uM, uN, uLift} (S := S)
        (a ⊗ₜ[ULift.{uLift} S] b) =
      a.down ⊗ₜ[S] b.down := by
  -- Expose only the bundled semilinear congruence so its public pure-tensor lemma applies.
  change TensorProduct.congr
    (uliftSemilinearEquiv (S := S) (P := M))
    (uliftSemilinearEquiv (S := S) (P := N))
    (a ⊗ₜ[ULift.{uLift} S] b) = a.down ⊗ₜ[S] b.down
  rw [TensorProduct.congr_tmul]
  -- Both semilinear factor equivalences evaluate by `ULift.down`.
  rfl

end TauCeti
