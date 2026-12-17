/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Evaluation and injectivity lemmas for direct sums of modules

Provides `@[simp]` evaluation lemmas for Mathlib's `DirectSum.linearEquivFunOnFintype`, and an
injectivity criterion for the linear map out of a direct sum.

## Main results

* `DirectSum.linearEquivFunOnFintype_symm_apply`: componentwise evaluation of the inverse of
  `DirectSum.linearEquivFunOnFintype`.
* `iSupIndep.directSum_toModule_injective`: the map `⨁ i, M i → N` induced by injective linear
  maps `M i → N` with independent ranges is injective.
-/

public section

open scoped DirectSum

namespace DirectSum

universe u w₁ w₂

/-- The ranges of the linear summand inclusions span the external direct sum. -/
theorem iSup_range_lof (R : Type u) (ι : Type w₂) (P : ι → Type w₁)
    [Semiring R] [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] [DecidableEq ι] :
    (⨆ i, LinearMap.range (lof R ι P i)) = ⊤ := by
  simpa only [lof] using (DFinsupp.iSup_range_lsingle (R := R) (M := P))

/-- Componentwise evaluation of the inverse of `DirectSum.linearEquivFunOnFintype`. -/
@[simp]
theorem linearEquivFunOnFintype_symm_apply (A ι : Type*) {M : ι → Type*}
    [Semiring A] [Fintype ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (f : ∀ i, M i) (i : ι) :
    (DirectSum.linearEquivFunOnFintype A ι M).symm f i = f i := by
  simpa [DirectSum.linearEquivFunOnFintype_apply] using
    congr_fun ((DirectSum.linearEquivFunOnFintype A ι M).apply_symm_apply f) i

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
