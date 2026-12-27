/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Additive maps and spans

Let `X` be a module over a semiring `O` and `s` a set spanning `X`. Two additive maps out of `X`
that agree on all multiples `t • u` with `t : O` and `u ∈ s` are equal, by induction on the span
(`Submodule.closure_induction`, whose generator case is exactly such a multiple). The maps need
not be `O`-linear: this applies, for
example, to characters `X →+ ℚ/ℤ` of an `O`-module.

Likewise, an additive map to a ring that takes integer values on a set takes integer values on the
subgroup it generates.

## Main results

* `AddMonoidHom.ext_of_span_eq_top`: additive maps agreeing on the multiples of a spanning set are
  equal.
* `Submodule.exists_intCast_eq_of_mem_span_int`: an additive map with integer values on `s` has
  integer values on the `ℤ`-span of `s`.
* `Submodule.map_smul_mem_of_mem_span`: for additive `f`, an additive submonoid `W` and an ideal
  `J` of `R`, the condition `f (b • x) ∈ W` for every `b ∈ J` extends from `X` to its `R`-span.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/Mirror.lean`:
`New.Selmer.characterModule_eq_zero_of_span`, which is the case of a character and zero of
`AddMonoidHom.ext_of_span_eq_top`.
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

/-- An additive map to a ring that takes integer values on `s` takes integer values on the `ℤ`-span
of `s`. -/
theorem Submodule.exists_intCast_eq_of_mem_span_int {X A F : Type*} [AddCommGroup X] [Ring A]
    [FunLike F X A] [AddMonoidHomClass F X A] {f : F} {s : Set X} (hs : ∀ x ∈ s, ∃ n : ℤ, f x = n)
    {x : X} (hx : x ∈ Submodule.span ℤ s) : ∃ n : ℤ, f x = n := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by simp [hm, hn]⟩
  | smul a x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨a * n, by simp [hn]⟩

/-- Let `f : M →+ B` be additive, `W` an additive submonoid of `B` and `J` an ideal of `R`.
If `f (b • x) ∈ W` for every `x ∈ X` and `b ∈ J`, the same holds for every `x` in the
`R`-span of `X`. -/
theorem Submodule.map_smul_mem_of_mem_span {R M B : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddMonoid B] (f : M →+ B) (W : AddSubmonoid B) (J : Ideal R) {X : Set M}
    (h : ∀ x ∈ X, ∀ b ∈ J, f (b • x) ∈ W) {x : M} (hx : x ∈ Submodule.span R X) :
    ∀ b ∈ J, f (b • x) ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    intro b hb
    rw [smul_add, map_add]
    exact W.add_mem (hx b hb) (hy b hb)
  | smul a x _ hx =>
    intro b hb
    rw [smul_smul, mul_comm b a]
    exact hx (a * b) (Ideal.mul_mem_left _ a hb)
