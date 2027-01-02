/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
import TauCeti.Algebra.Module.LinearMap.Index

/-!
# Injectivity and surjectivity in commutative squares with a regularity property

Let `f : M → N` and `f' : M' → N'` be linear maps related by injective linear maps `i : M' → M` and
`j : N' → N` with `f (i x) = j (f' x)`, such that every `x` with `f x` in the image of `j` lies in
the image of `i`. Then `f` is injective exactly when `f'` is
(`LinearMap.injective_iff_of_regularity`). If moreover `range f ⊔ range j = ⊤`, then `f` is
surjective, or bijective, exactly when `f'` is (`LinearMap.surjective_iff_of_regularity`,
`LinearMap.bijective_iff_of_regularity`).

These follow from the comparison of the kernels and ranges of `f` and `f'` in
`TauCeti.Algebra.Module.LinearMap.Index`, which also compares their indices. For an elliptic
operator, where the hypothesis is elliptic regularity, they say that being injective, surjective or
bijective does not depend on the Sobolev order.
-/

public section

namespace LinearMap

variable {R M N M' N' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'} {i : M' →ₗ[R] M} {j : N' →ₗ[R] N}

/-- In a commutative square with the regularity property and `i`, `j` injective, `f` is injective
exactly when `f'` is. -/
theorem injective_iff_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) :
    Function.Injective f ↔ Function.Injective f' := by
  rw [← ker_eq_bot, ← ker_eq_bot, ← map_ker_eq_ker_of_regularity hcomm hj hreg]
  exact (Submodule.map_injective_of_injective hi).eq_iff' (Submodule.map_bot _)

/-- In a commutative square with the regularity property, `j` injective and
`range f ⊔ range j = ⊤`, `f` is surjective exactly when `f'` is. -/
theorem surjective_iff_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x)
    (hsup : range f ⊔ range j = ⊤) :
    Function.Surjective f ↔ Function.Surjective f' := by
  rw [← range_eq_top, ← range_eq_top, ← comap_range_eq_range_of_regularity hcomm hj hreg]
  refine ⟨fun h ↦ by rw [h, Submodule.comap_top], fun h ↦ ?_⟩
  rwa [sup_eq_left.2 (range_le_iff_comap.2 h)] at hsup

/-- In a commutative square with the regularity property, `i`, `j` injective and
`range f ⊔ range j = ⊤`, `f` is bijective exactly when `f'` is. -/
theorem bijective_iff_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) (hsup : range f ⊔ range j = ⊤) :
    Function.Bijective f ↔ Function.Bijective f' :=
  and_congr (injective_iff_of_regularity hcomm hi hj hreg)
    (surjective_iff_of_regularity hcomm hj hreg hsup)

end LinearMap
