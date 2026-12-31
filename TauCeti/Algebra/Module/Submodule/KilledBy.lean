/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.Submodule.Lineal

/-!
# The largest submodule killed by a ring element

Let `a` be an element of a ring `R`, not assumed commutative, and let `M` be an `R`-module. The
elements of `M` killed by `a` form an additive subgroup, but in general not a submodule. The largest
submodule contained in it, `Submodule.killedBy M a`, consists of the `x` with `a r x = 0` for all
`r : R`. For an idempotent `e` it is the largest submodule of `M` whose corner at `e` is zero.

## Main definitions

* `Submodule.killedBy`: the largest submodule of `M` killed by `a`.

## Main results

* `Submodule.mem_killedBy`: `x ∈ killedBy M a` if and only if `a r x = 0` for all `r`.
* `Submodule.le_killedBy_iff` and `Submodule.le_killedBy_iff_smul_eq_bot`: a submodule `X` is
  contained in `killedBy M a` if and only if `a` kills `X`, that is `a X = 0`.
* `Submodule.killedBy_le_comap` and `Submodule.comap_killedBy_of_injective`: linear maps preserve
  these submodules, and injective ones also reflect them.
-/

public section

open scoped Pointwise

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {a : R}

variable (M) in
/-- The largest submodule of `M` killed by the ring element `a`: the elements all of whose
multiples are killed by `a`. -/
def killedBy (a : R) : Submodule R M :=
  (DistribSMul.toAddMonoidHom M a).ker.lineal R

@[simp]
theorem mem_killedBy {x : M} : x ∈ killedBy M a ↔ ∀ r : R, a • r • x = 0 := by
  simp [killedBy, AddMonoidHom.mem_ker]

/-- A submodule is contained in `killedBy M a` exactly when `a` kills each of its elements. -/
theorem le_killedBy_iff {X : Submodule R M} : X ≤ killedBy M a ↔ ∀ x ∈ X, a • x = 0 :=
  AddSubgroup.le_lineal_iff

/-- A submodule `X` is contained in `killedBy M a` exactly when `a X = 0`. -/
theorem le_killedBy_iff_smul_eq_bot {X : Submodule R M} :
    X ≤ killedBy M a ↔ a • X.restrictScalars ℤ = ⊥ := by
  simp [le_killedBy_iff, Submodule.eq_bot_iff, mem_smul_pointwise_iff_exists]

/-- The element `a` kills `killedBy M a`. -/
theorem smul_eq_zero_of_mem_killedBy {x : M} (hx : x ∈ killedBy M a) : a • x = 0 :=
  le_killedBy_iff.mp le_rfl x hx

/-- A linear map carries the largest submodule killed by `a` into the largest submodule killed by
`a`. -/
theorem killedBy_le_comap (f : M →ₗ[R] N) : killedBy M a ≤ (killedBy N a).comap f := by
  intro x hx
  simp only [mem_comap, mem_killedBy, ← map_smul] at hx ⊢
  simp [hx]

/-- The largest submodule killed by `a` is pulled back to the largest submodule killed by `a`
along an injective linear map. -/
theorem comap_killedBy_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    (killedBy N a).comap f = killedBy M a := by
  ext x
  simp only [mem_comap, mem_killedBy, ← map_smul, map_eq_zero_iff f hf]

end Submodule
