/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.BimoduleCommutator
public import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# Twisted commutators

Let `σ` be a ring endomorphism of `A`. The **twisted commutator submodule** `[A, A]_σ` is the span
of the twisted commutators `x * y - y * σ x`. The quotient `A / [A, A]_σ` is the `σ`-twisted
cocenter of `A`. Linear maps out of it are the `σ`-twisted traces, that is, the linear maps `f` on
`A` with `f (x * y) = f (y * σ x)`.

This is the commutator submodule `TauCeti.bimoduleCommutator` of the bimodule `A` on which `A` acts
on the left by multiplication, and on the right by multiplication through `σ`. For `σ = id` it is
`TauCeti.commutatorSubmodule`.

## Main definitions

* `TauCeti.twistedCommutatorSubmodule`: the span of the twisted commutators.

## Main results

* `TauCeti.twistedCommutatorSubmodule_def`: it is the span of the elements `x * y - y * σ x`.
* `TauCeti.twistedCommutatorSubmodule_le_iff`: it lies in a submodule exactly when all twisted
  commutators do.
* `TauCeti.twistedCommutatorSubmodule_le_ker_iff`: a linear map kills it exactly when it is a
  twisted trace.
* `TauCeti.self_sModEq_map`: `σ` acts trivially on the twisted cocenter.
* `TauCeti.sModEq_twistedCommutatorSubmodule_of_isUnit_of_mul_eq`: twisted conjugate elements have
  the same class.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §5.
-/

public section

open MulOpposite

namespace TauCeti

section Semiring

variable (k : Type*) {A : Type*} [Semiring k] [Ring A] [Module k A] (σ : A →+* A)

/-- The submodule `[A, A]_σ` spanned by the twisted commutators `x * y - y * σ x`. It is the
commutator submodule of the bimodule `A` with right action `y • x = y * σ x`. -/
def twistedCommutatorSubmodule : Submodule k A :=
  letI : Module Aᵐᵒᵖ A := Module.compHom A (RingHom.op σ)
  bimoduleCommutator k A A

variable {k σ}

/-- The submodule `[A, A]_σ` lies in a submodule exactly when all twisted commutators do. -/
theorem twistedCommutatorSubmodule_le_iff {S : Submodule k A} :
    twistedCommutatorSubmodule k σ ≤ S ↔ ∀ x y : A, x * y - y * σ x ∈ S := by
  let _ : Module Aᵐᵒᵖ A := Module.compHom A (RingHom.op σ)
  -- By the definition of `Module.compHom`, the right action of `x` on `y` is `y * σ x`.
  have h (x y : A) : op x • y = y * σ x := rfl
  rw [twistedCommutatorSubmodule, bimoduleCommutator_le_iff]
  simp only [h, smul_eq_mul]
  -- The two kinds of commutators differ by the sign of `x`.
  constructor <;> intro hS x y <;> simpa [neg_add_eq_sub] using hS (-x) y

/-- The twisted commutators `x * y - y * σ x` belong to `[A, A]_σ`. -/
@[simp]
theorem mul_sub_mul_map_mem_twistedCommutatorSubmodule (x y : A) :
    x * y - y * σ x ∈ twistedCommutatorSubmodule k σ :=
  twistedCommutatorSubmodule_le_iff.mp le_rfl x y

variable (k σ) in
/-- The submodule `[A, A]_σ` is the span of the twisted commutators `x * y - y * σ x`. -/
theorem twistedCommutatorSubmodule_def :
    twistedCommutatorSubmodule k σ =
      Submodule.span k (Set.range fun p : A × A ↦ p.1 * p.2 - p.2 * σ p.1) := by
  refine le_antisymm
    (twistedCommutatorSubmodule_le_iff.mpr fun x y ↦ Submodule.subset_span ⟨(x, y), rfl⟩)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩
  exact mul_sub_mul_map_mem_twistedCommutatorSubmodule p.1 p.2

/-- A linear map kills `[A, A]_σ` exactly when it is a `σ`-twisted trace. -/
theorem twistedCommutatorSubmodule_le_ker_iff {M : Type*} [AddCommMonoid M] [Module k M]
    (f : A →ₗ[k] M) :
    twistedCommutatorSubmodule k σ ≤ LinearMap.ker f ↔ ∀ x y : A, f (x * y) = f (y * σ x) := by
  let _ : Module Aᵐᵒᵖ A := Module.compHom A (RingHom.op σ)
  -- By the definition of `Module.compHom`, the right action of `x` on `y` is `y * σ x`.
  have h (x y : A) : op x • y = y * σ x := rfl
  rw [twistedCommutatorSubmodule, bimoduleCommutator_le_ker_iff]
  simp only [h, smul_eq_mul, eq_comm]

/-- Twisting by the identity gives the commutator submodule. -/
@[simp]
theorem twistedCommutatorSubmodule_id :
    twistedCommutatorSubmodule k (RingHom.id A) = commutatorSubmodule k A :=
  le_antisymm (twistedCommutatorSubmodule_le_iff.mpr (by simp))
    (commutatorSubmodule_le_iff.mpr fun x y ↦ by
      simpa using mul_sub_mul_map_mem_twistedCommutatorSubmodule (σ := RingHom.id A) x y)

end Semiring

section Ring

variable (k : Type*) {A : Type*} [Ring k] [Ring A] [Module k A] (σ : A →+* A)

/-- In the twisted cocenter, `[x * y] = [y * σ x]`. -/
theorem mul_sModEq_mul_map (x y : A) : x * y ≡ y * σ x [SMOD twistedCommutatorSubmodule k σ] :=
  SModEq.sub_mem.mpr (mul_sub_mul_map_mem_twistedCommutatorSubmodule x y)

/-- The endomorphism `σ` acts trivially on the twisted cocenter. -/
theorem self_sModEq_map (x : A) : x ≡ σ x [SMOD twistedCommutatorSubmodule k σ] := by
  simpa using mul_sModEq_mul_map k σ x 1

variable {σ} in
/-- **Twisted conjugate elements have the same class in the twisted cocenter**: if `u` is a unit and
`u * x = y * σ u`, so that `x = u⁻¹ * y * σ u`, then `[x] = [y]`. -/
theorem sModEq_twistedCommutatorSubmodule_of_isUnit_of_mul_eq {u x y : A} (hu : IsUnit u)
    (h : u * x = y * σ u) : x ≡ y [SMOD twistedCommutatorSubmodule k σ] := by
  obtain ⟨u, rfl⟩ := hu
  have key := mul_sModEq_mul_map k σ (↑u⁻¹ : A) (y * σ u)
  rwa [← h, Units.inv_mul_cancel_left, h, mul_assoc, ← map_mul, Units.mul_inv, map_one,
    mul_one] at key

end Ring

end TauCeti
