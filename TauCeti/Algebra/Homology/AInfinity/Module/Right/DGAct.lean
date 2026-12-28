/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The operations of a differential right module

Let `M` be a right module over an algebra `A`, with a linear map `dM : M → M`. The operations
`m₁ = dM`, `m₂(m, a) = m a` and `m_{n+1} = 0` for `n ≥ 2`, written with the algebra inputs first,
form the family `TauCeti.AInfinity.dgAct`. These are the operations of a differential right module
seen as an `A∞` module, both ungraded
(`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`) and curved
(`TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule`).

## Main definitions

* `TauCeti.AInfinity.dgAct`: the operations `m₁ = dM`, `m₂` the right action, and zero beyond.
-/

public section

open MulOpposite

namespace TauCeti

namespace AInfinity

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The operations of a right module with a linear map `dM`, the algebra inputs first: `dgAct dM n`
is `m_{n+1}`, where `m₁ = dM`, `m₂` is the right action and `m_{n+1} = 0` for `n ≥ 2`. These are the
operations of a differential right module, ungraded
(`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`) or curved
(`TauCeti.IsCurvedDGRightModule.toCurvedAInfinityRightModule`). -/
noncomputable def dgAct (dM : M →ₗ[R] M) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ dM
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) A (M →ₗ[R] M) 0
    ((Algebra.lsmul R R M).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
  | _ + 2 => 0

/-- The operation without algebra inputs is `dM`. The arity is only required to equal `0`, so that
the lemma applies to arities such as `1 - 1`. -/
theorem dgAct_apply_of_eq_zero (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 0) (a : Fin n → A) (m : M) :
    dgAct (R := R) dM n a m = dM m := by
  subst hn
  rfl

/-- The operation with one algebra input is the right action. The arity is only required to equal
`1`, so that the lemma applies to arities such as `2 - 1`. -/
theorem dgAct_apply_of_eq_one (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 1) (a : Fin n → A) (m : M) :
    dgAct (R := R) dM n a m = op (a ⟨0, by omega⟩) • m := by
  subst hn
  rfl

/-- The operations with at least two algebra inputs vanish. -/
theorem dgAct_eq_zero_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) :
    dgAct (R := R) (A := A) dM n = 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

/-- The operations with at least two algebra inputs vanish on all inputs. -/
theorem dgAct_apply_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A) (m : M) :
    dgAct (R := R) dM n a m = 0 := by
  rw [dgAct_eq_zero_of_two_le dM hn]
  rfl

end AInfinity

end TauCeti
