/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Evaluation and injectivity lemmas for direct sums of modules

Provides `@[simp]` evaluation lemmas for Mathlib's `DirectSum.linearEquivFunOnFintype`, an
injectivity criterion for the linear map out of a direct sum, and componentwise descriptions of the
elements of a direct sum `⨁ i, M i` and of its submodule `I • ⨁ i, M i`.

## Main results

* `DirectSum.linearEquivFunOnFintype_symm_apply`: componentwise evaluation of the inverse of
  `DirectSum.linearEquivFunOnFintype`.
* `iSupIndep.directSum_toModule_injective`: the map `⨁ i, M i → N` induced by injective linear
  maps `M i → N` with independent ranges is injective.
* `DirectSum.exists_coe_eq_iff`: a family is an element of the direct sum exactly when all but
  finitely many of its members vanish.
* `Ideal.mem_smul_top_directSum_iff`: `I • ⨁ i, M i` consists of the elements whose components lie
  in `I • M i`.
-/

public section

open scoped DirectSum

namespace DirectSum

/-- Componentwise evaluation of the inverse of `DirectSum.linearEquivFunOnFintype`. -/
@[simp]
theorem linearEquivFunOnFintype_symm_apply (A ι : Type*) {M : ι → Type*}
    [Semiring A] [Fintype ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (f : ∀ i, M i) (i : ι) :
    (DirectSum.linearEquivFunOnFintype A ι M).symm f i = f i := by
  simpa [DirectSum.linearEquivFunOnFintype_apply] using
    congr_fun ((DirectSum.linearEquivFunOnFintype A ι M).apply_symm_apply f) i

/-- A family `f` is the family of components of an element of the direct sum exactly when all but
finitely many of its members vanish. -/
theorem exists_coe_eq_iff {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)] {f : ∀ i, M i} :
    (∃ v : ⨁ i, M i, ⇑v = f) ↔ ∀ᶠ i in Filter.cofinite, f i = 0 := by
  classical
  refine ⟨?_, fun hf ↦ ⟨DirectSum.mk M (Filter.eventually_cofinite.1 hf).toFinset fun i ↦ f i,
    funext fun i ↦ ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact Filter.eventually_cofinite.2 (DFinsupp.finite_support v)
  · by_cases hi : f i = 0
    · rw [DirectSum.mk_apply_of_notMem (by simpa using hi), hi]
    · rw [DirectSum.mk_apply_of_mem (by simpa using hi)]

end DirectSum

/-- The linear map `⨁ i, M i → N` induced by injective linear maps `f i : M i → N` whose ranges
are independent is injective. -/
theorem iSupIndep.directSum_toModule_injective {R ι N : Type*} {M : ι → Type*} [Ring R]
    [DecidableEq ι] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]
    {f : ∀ i, M i →ₗ[R] N} (hind : iSupIndep fun i ↦ LinearMap.range (f i))
    (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (DirectSum.toModule R ι N f) := by
  -- `f` factors through the inclusion of the direct sum of its ranges.
  have hfac : DirectSum.toModule R ι N f =
      DirectSum.coeLinearMap (fun i ↦ LinearMap.range (f i)) ∘ₗ
        DirectSum.lmap fun i ↦ (f i).rangeRestrict :=
    DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by simp [DirectSum.lmap_lof]
  -- `DirectSum.coeLinearMap` is by definition `DFinsupp.lsum` of the inclusions, the form in
  -- which `iSupIndep.dfinsupp_lsum_injective` states injectivity.
  have hcoe : Function.Injective (DirectSum.coeLinearMap fun i ↦ LinearMap.range (f i)) :=
    hind.dfinsupp_lsum_injective
  rw [hfac, LinearMap.coe_comp]
  exact hcoe.comp <| (DirectSum.lmap_injective _).2 fun i ↦
    (LinearMap.injective_rangeRestrict_iff _).2 (hf i)

/-- For an ideal `I`, the submodule `I • ⨁ i, M i` consists of the elements all of whose components
lie in `I • M i`. The version for a finite product is `Ideal.mem_smul_top_pi_iff`. -/
theorem Ideal.mem_smul_top_directSum_iff {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (I : Ideal R) {v : ⨁ i, M i} :
    v ∈ I • (⊤ : Submodule R (⨁ i, M i)) ↔ ∀ i, v i ∈ I • (⊤ : Submodule R (M i)) := by
  classical
  refine ⟨fun hv i ↦ Submodule.smul_top_le_comap_smul_top I (DirectSum.component R ι M i) hv,
    fun hv ↦ ?_⟩
  rw [← DirectSum.sum_support_of v]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_top_le_comap_smul_top I (DirectSum.lof R ι M i) (hv i)
