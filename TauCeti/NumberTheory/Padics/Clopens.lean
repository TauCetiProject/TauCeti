/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Sets.Clopens

/-!
# Traces on `ℤ_p` of scaled clopen subsets of `ℚ_p`

A clopen subset `U` of `ℚ_p` is described by the clopen subsets `p^n U ∩ ℤ_p` of `ℤ_p`, for
`n ≥ 0`: the `n`-th one is `U ∩ p^{-n} ℤ_p`, transported to `ℤ_p` by `x ↦ p^n x`. This file
constructs them.

## Main definitions

* `TopologicalSpace.Clopens.padicIntTrace`: the clopen subset `p^n U ∩ ℤ_p` of `ℤ_p`.

## Main results

* `TopologicalSpace.Clopens.mem_padicIntTrace`: `y ∈ p^n U ∩ ℤ_p` exactly when `p^{-n} y ∈ U`.
* `TopologicalSpace.Clopens.comap_mulLeft_padicIntTrace_succ`: the preimage of `p^{n+1} U ∩ ℤ_p`
  under multiplication by `p` is `p^n U ∩ ℤ_p`.
-/

public noncomputable section

namespace TopologicalSpace.Clopens

variable {p : ℕ} [Fact p.Prime]

/-- The clopen subset `p^n U ∩ ℤ_p` of `ℤ_p` attached to a clopen subset `U` of `ℚ_p`. -/
def padicIntTrace (U : Clopens ℚ_[p]) (n : ℕ) : Clopens ℤ_[p] :=
  U.comap ⟨fun y ↦ ((p : ℚ_[p]) ^ n)⁻¹ * y, by fun_prop⟩

/-- A `p`-adic integer `y` lies in `p^n U` exactly when `p^{-n} y` lies in `U`. -/
@[simp]
theorem mem_padicIntTrace {U : Clopens ℚ_[p]} {n : ℕ} {y : ℤ_[p]} :
    y ∈ U.padicIntTrace n ↔ ((p : ℚ_[p]) ^ n)⁻¹ * y ∈ U :=
  mem_comap

/-- The trace of the empty set is empty. -/
@[simp]
theorem padicIntTrace_bot (n : ℕ) : (⊥ : Clopens ℚ_[p]).padicIntTrace n = ⊥ :=
  comap_bot _

/-- The trace of `ℚ_p` is `ℤ_p`. -/
@[simp]
theorem padicIntTrace_top (n : ℕ) : (⊤ : Clopens ℚ_[p]).padicIntTrace n = ⊤ :=
  comap_top _

/-- Traces commute with intersections. -/
@[simp]
theorem padicIntTrace_inf (U V : Clopens ℚ_[p]) (n : ℕ) :
    (U ⊓ V).padicIntTrace n = U.padicIntTrace n ⊓ V.padicIntTrace n :=
  comap_inf _ U V

/-- Traces commute with unions. -/
@[simp]
theorem padicIntTrace_sup (U V : Clopens ℚ_[p]) (n : ℕ) :
    (U ⊔ V).padicIntTrace n = U.padicIntTrace n ⊔ V.padicIntTrace n :=
  comap_sup _ U V

/-- The `p`-adic integers `y` with `p y ∈ p^{n+1} U` are those with `y ∈ p^n U`. -/
@[simp]
theorem comap_mulLeft_padicIntTrace_succ (U : Clopens ℚ_[p]) (n : ℕ) :
    (U.padicIntTrace (n + 1)).comap (ContinuousMap.mulLeft (p : ℤ_[p])) = U.padicIntTrace n := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine SetLike.ext fun y ↦ ?_
  rw [mem_comap, mem_padicIntTrace, mem_padicIntTrace, ContinuousMap.coe_mulLeft,
    PadicInt.coe_mul, PadicInt.coe_natCast, pow_succ, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hp]

end TopologicalSpace.Clopens
