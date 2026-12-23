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
that agree on all multiples `t • u` with `t : O` and `u ∈ s` are equal, since the elements all of
whose multiples they agree on form a submodule. The maps need not be `O`-linear: this applies, for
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
  -- the elements all of whose multiples `f` and `g` agree on form a submodule containing `s`
  let p : Submodule O X :=
    { carrier := {x | ∀ t : O, f (t • x) = g (t • x)}
      add_mem' := fun hx hy t ↦ by rw [smul_add, map_add, map_add, hx t, hy t]
      zero_mem' := fun t ↦ by rw [smul_zero, map_zero, map_zero]
      smul_mem' := fun r x hx t ↦ by rw [smul_smul]; exact hx (t * r) }
  ext x
  have hx : x ∈ p :=
    Submodule.span_le (p := p) |>.2 (fun u hu t ↦ h t u hu) (hs ▸ Submodule.mem_top)
  simpa using hx 1
