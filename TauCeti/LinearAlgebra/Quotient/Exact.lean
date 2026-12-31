/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Exact

/-!
# Exact sequences of quotient modules

For an injection `f : M → N` with projective cokernel and a submodule `S` of `M`, this file
provides an abstract linear isomorphism `N / f(S) ≃ (M / S) × (N / f(M))`.
This permits finite projectivity and constant ranks to be transported along injections.

For any `f : M → P` and a submodule `N` of `f(M)`, the sequence `M / f⁻¹(N) → P / N → P / f(M)` is
exact (`Submodule.exact_mapQ_comap_factor`).
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (p : Submodule R M)

/-- For an injective map with projective cokernel, `N ⧸ p.map f` is noncanonically linearly
isomorphic to `(M ⧸ p) × (N ⧸ LinearMap.range f)`. -/
theorem nonempty_quotient_map_equiv_prod (f : M →ₗ[R] N) (hf : Function.Injective f)
    [Module.Projective R (N ⧸ LinearMap.range f)] :
    Nonempty ((N ⧸ p.map f) ≃ₗ[R] (M ⧸ p) × (N ⧸ LinearMap.range f)) := by
  have h := p.subtype.exact_cokerToCokerComp_factor f
  obtain ⟨e, _, _⟩ := h.exists_linearEquiv_prod_of_projective
    (p.subtype.cokerToCokerComp_injective f hf) (factor_surjective _)
  let e₁ : (N ⧸ p.map f) ≃ₗ[R] N ⧸ LinearMap.range (f ∘ₗ p.subtype) :=
    quotEquivOfEq _ _ (by rw [LinearMap.range_comp, range_subtype])
  let e₂ : (M ⧸ LinearMap.range p.subtype) ≃ₗ[R] M ⧸ p :=
    quotEquivOfEq _ _ (range_subtype p)
  exact ⟨e₁.trans (e.trans (e₂.prodCongr (LinearEquiv.refl _ _)))⟩

open LinearMap in
/-- For `N ≤ range f`, the sequence `M ⧸ f⁻¹(N) → P ⧸ N → P ⧸ range f` is exact. Its first map is
injective and its second map is surjective. -/
theorem exact_mapQ_comap_factor {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] P} {N : Submodule R P} (h : N ≤ range f) :
    Function.Exact ((N.comap f).mapQ N f le_rfl) (factor h) := by
  rw [LinearMap.exact_iff, factor, ker_mapQ, range_mapQ, comap_id]

end Submodule
