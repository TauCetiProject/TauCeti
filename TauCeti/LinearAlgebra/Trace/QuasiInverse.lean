/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace

/-!
# Traces of endomorphisms intertwined by quasi-inverse maps

Let `Φ : M → N` and `Ψ : N → M` be linear maps between finite free modules whose two composites
are multiplication by the same scalar `c`, as for an isogeny of abelian varieties and its
quasi-inverse, which compose to multiplication by the degree. If `Φ` intertwines endomorphisms `f`
of `M` and `g` of `N`, then `c * tr f = c * tr g`: by cyclicity of the trace,
`c * tr f = tr (Ψ ∘ Φ ∘ f) = tr (Ψ ∘ g ∘ Φ) = tr (g ∘ Φ ∘ Ψ) = c * tr g`. Over `ℤ` with `c ≠ 0`
this shows that `f` and `g` have the same trace, without passing to `ℚ`, where `Φ` would become
an isomorphism.

## Main results

* `LinearMap.mul_trace_eq_mul_trace_of_comp_eq_smul`: the identity `c * tr f = c * tr g`.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- Let `Φ : M → N` and `Ψ : N → M` be linear maps with `Ψ ∘ Φ = c • id` and `Φ ∘ Ψ = c • id`.
If `Φ ∘ f = g ∘ Φ`, then `c * tr f = c * tr g`. -/
theorem mul_trace_eq_mul_trace_of_comp_eq_smul (Φ : M →ₗ[R] N) (Ψ : N →ₗ[R] M) (c : R)
    (hΨΦ : Ψ ∘ₗ Φ = c • LinearMap.id) (hΦΨ : Φ ∘ₗ Ψ = c • LinearMap.id) {f : M →ₗ[R] M}
    {g : N →ₗ[R] N} (h : Φ ∘ₗ f = g ∘ₗ Φ) :
    c * trace R M f = c * trace R N g := by
  calc c * trace R M f = trace R M ((Ψ ∘ₗ Φ) ∘ₗ f) := by
        rw [hΨΦ, smul_comp, id_comp, map_smul, smul_eq_mul]
    _ = trace R N ((g ∘ₗ Φ) ∘ₗ Ψ) := by
        rw [comp_assoc, h]
        exact trace_comp_comm' (g ∘ₗ Φ) Ψ
    _ = c * trace R N g := by
        rw [comp_assoc, hΦΨ, comp_smul, comp_id, map_smul, smul_eq_mul]

end LinearMap
