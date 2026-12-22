/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# The base constructor `RootPairing.Base.mk'`

Mathlib's `RootPairing.Base.mk'` builds a base of a finite crystallographic reduced root system
over a field of characteristic zero from a linearly independent set of roots such that every root
is a nonnegative or a nonpositive integer combination of them. This file records its support, so
that users of the constructor need not unfold its definition.

## Main results

* `RootPairing.Base.coe_support_mk'`: the support of `RootPairing.Base.mk' P s hli hsp` is `s`.
* `RootPairing.Base.mem_support_mk'`: membership in the support of `RootPairing.Base.mk'`.
-/

public section

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic] [P.IsRootSystem]
  [P.IsReduced]

/-- The support of the base `RootPairing.Base.mk' P s hli hsp` is `s`. -/
@[simp]
theorem Base.coe_support_mk' (s : Set ι) (hli : LinearIndepOn K P.root s)
    (hsp : ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' s)) :
    ((Base.mk' P s hli hsp).support : Set ι) = s := by
  simp [Base.mk']

/-- An index lies in the support of the base `RootPairing.Base.mk' P s hli hsp` exactly when it
lies in `s`. -/
@[simp]
theorem Base.mem_support_mk' (s : Set ι) (hli : LinearIndepOn K P.root s)
    (hsp : ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' s)) {i : ι} :
    i ∈ (Base.mk' P s hli hsp).support ↔ i ∈ s := by
  rw [← Finset.mem_coe, coe_support_mk']

end RootPairing
