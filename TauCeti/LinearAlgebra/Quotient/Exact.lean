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

For a short exact sequence `0 → K' → E → Q → 0`, a linear equivalence `V ≃ E` which carries a
submodule `K` of `V` onto the image of `K'` induces `K × (V ⧸ K) ≃ K' × Q`
(`Function.Exact.exists_linearEquiv_prod_quotient`).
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

end Submodule

namespace Function.Exact

variable {R V E K' Q : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
  [AddCommGroup K'] [Module R K'] [AddCommGroup Q] [Module R Q]

/-- Let `0 → K' → E → Q → 0` be exact, and let `θ : V ≃ E` carry `K ⊆ V` onto the image of `K'`.
Then `K × (V ⧸ K) ≃ K' × Q`, by the maps that `θ` induces on the two factors. -/
theorem exists_linearEquiv_prod_quotient {ι : K' →ₗ[R] E} {π : E →ₗ[R] Q} (h : Exact ι π)
    (hι : Injective ι) (hπ : Surjective π) (θ : V ≃ₗ[R] E) {K : Submodule R V}
    (hK : K.map θ.toLinearMap = LinearMap.range ι) :
    ∃ e : (K × V ⧸ K) ≃ₗ[R] K' × Q, ∀ (x : K) (v : V),
      ι (e (x, Submodule.Quotient.mk v)).1 = θ x ∧
        (e (x, Submodule.Quotient.mk v)).2 = π (θ v) := by
  let i := LinearEquiv.ofInjective ι hι
  refine ⟨((θ.submoduleMap K).trans ((LinearEquiv.ofEq _ _ hK).trans i.symm)).prodCongr
    ((Submodule.Quotient.equiv K _ θ hK).trans (h.linearEquivOfSurjective hπ)),
    fun x v ↦ ⟨?_, ?_⟩⟩
  · simp [i]
  · simp only [LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
      Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
    rw [← h.linearEquivOfSurjective_symm_apply hπ, LinearEquiv.apply_symm_apply]

end Function.Exact
