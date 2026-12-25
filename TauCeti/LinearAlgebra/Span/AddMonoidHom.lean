/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Additive maps agreeing on the multiples of a spanning set

Let `X` be a module over a semiring `O` and `s` a set spanning `X`. Two additive maps out of `X`
that agree on all multiples `t • u` with `t : O` and `u ∈ s` are equal, by induction on the span
(`Submodule.closure_induction`, whose generator case is exactly such a multiple). The maps need
not be `O`-linear: this applies, for
example, to characters `X →+ ℚ/ℤ` of an `O`-module.

## Main results

* `AddMonoidHom.ext_of_span_eq_top`: additive maps agreeing on the multiples of a spanning set are
  equal.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/Mirror.lean`:
`New.Selmer.characterModule_eq_zero_of_span`, which is the case of a character and zero.
-/

public section

/-- Two additive maps out of an `O`-module `X` that agree on all multiples `t • u` of the members
`u` of a set spanning `X` are equal. -/
theorem AddMonoidHom.ext_of_span_eq_top {O X A : Type*} [Semiring O] [AddCommMonoid X]
    [Module O X] [AddMonoid A] {s : Set X} (hs : Submodule.span O s = ⊤) {f g : X →+ A}
    (h : ∀ t : O, ∀ u ∈ s, f (t • u) = g (t • u)) : f = g := by
  ext x
  have hx : x ∈ Submodule.span O s := hs ▸ Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul_mem t u hu => exact h t u hu
