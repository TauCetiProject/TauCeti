/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Exact sequences of quotient modules

For any `f : M → P` and a submodule `N` of `f(M)`, the sequence `M / f⁻¹(N) → P / N → P / f(M)` is
exact (`Submodule.exact_mapQ_comap_factor`).

For a short exact sequence `0 → K' → E → Q → 0`, a linear equivalence `V ≃ E` which carries a
submodule `K` of `V` onto the image of `K'` induces `K × (V ⧸ K) ≃ K' × Q`
(`Function.Exact.exists_linearEquiv_prod_quotient`).
-/

public section

namespace Submodule

open LinearMap in
/-- For `N ≤ range f`, the sequence `M ⧸ f⁻¹(N) → P ⧸ N → P ⧸ range f` is exact in the middle.
The first map is injective by `Submodule.mapQ_injective_iff`, and the second is surjective by
`Submodule.factor_surjective`. -/
theorem exact_mapQ_comap_factor {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] P} {N : Submodule R P} (h : N ≤ range f) :
    Function.Exact ((N.comap f).mapQ N f le_rfl) (factor h) := by
  rw [LinearMap.exact_iff, factor, ker_mapQ, range_mapQ, comap_id]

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
