/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Nilpotent endomorphisms and quotients

An endomorphism that is nilpotent on an invariant submodule `p` and induces a nilpotent
endomorphism of the quotient by `p` is nilpotent
(`Submodule.isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ`). This is the converse
direction of Mathlib's `Module.End.IsNilpotent.mapQ`, which passes nilpotence to the quotient.
It is the special case of `Module.End.isNilpotent_of_exact` for a submodule and its quotient. That
theorem is for an exact sequence `M → N → P` and endomorphisms of the three modules that commute
with its maps.
-/

public section

/-- **Nilpotence in an exact sequence.** Let `i : M → N` and `p : N → P` be linear maps with
`range i = ker p`, and let `a`, `f` and `c` be endomorphisms of `M`, `N` and `P` with
`f ∘ i = i ∘ a` and `p ∘ f = c ∘ p`. If `a` and `c` are nilpotent, then so is `f`. -/
theorem Module.End.isNilpotent_of_exact {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {i : M →ₗ[R] N} {p : N →ₗ[R] P} (hip : Function.Exact i p) {a : Module.End R M}
    {f : Module.End R N} {c : Module.End R P} (hi : f ∘ₗ i = i ∘ₗ a) (hp : p ∘ₗ f = c ∘ₗ p)
    (ha : IsNilpotent a) (hc : IsNilpotent c) : IsNilpotent f := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hc
  refine ⟨m + n, LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (hip ((f ^ n) y)).mp <| by
    simpa [hn] using (LinearMap.congr_fun (commute_pow_left_of_commute hp.symm n) y).symm
  rw [pow_add, mul_apply_eq_comp, ← hx]
  simpa [hm] using LinearMap.congr_fun (commute_pow_left_of_commute hi m) x

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- An endomorphism that is nilpotent on an invariant submodule and induces a nilpotent
endomorphism of the quotient is nilpotent. -/
theorem isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ (p : Submodule R V)
    (f : Module.End R V) (hp : p ≤ p.comap f) (hres : IsNilpotent (f.restrict hp))
    (hn : IsNilpotent (p.mapQ p f hp)) : IsNilpotent f :=
  Module.End.isNilpotent_of_exact (LinearMap.exact_subtype_mkQ p) (f.subtype_comp_restrict hp).symm
    (p.mapQ_mkQ p f).symm hres hn

end Submodule
