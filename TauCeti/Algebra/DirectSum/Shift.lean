/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Shifting the summands of a direct sum of modules

For a family of modules `M i` indexed by a type with an addition, an element `s` of the index type
and linear maps `f i : M i →ₗ[R] M (i + s)`, `DirectSum.shiftLinearMap s f` is the endomorphism of
`⨁ i, M i` sending the summand `i` to the summand `i + s` by `f i`. For instance, `U` acts on a
module over `R[U]` graded by `ℤ` by such a shift with `s = 1`.

## Main definitions

* `DirectSum.shiftLinearMap`: the endomorphism of `⨁ i, M i` given by `f i : M i → M (i + s)`.

## Main results

* `DirectSum.shiftLinearMap_lof`: the shift on a single summand.
* `DirectSum.lmap_shiftLinearMap`: summandwise maps `g i : M i → N i` commuting with two families
  of maps `M i → M (i + s)` and `N i → N (i + s)` commute with the corresponding shifts.
-/

public section

open scoped DirectSum

namespace DirectSum

variable {R ι : Type*} [Semiring R] [DecidableEq ι] [Add ι] {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (N i)]

/-- The **shift** of a direct sum by `s` along maps `f i : M i →ₗ[R] M (i + s)`: the endomorphism
of `⨁ i, M i` sending the summand `i` to the summand `i + s` by `f i`. -/
noncomputable def shiftLinearMap (s : ι) (f : ∀ i, M i →ₗ[R] M (i + s)) :
    (⨁ i, M i) →ₗ[R] ⨁ i, M i :=
  toModule R ι _ fun i ↦ lof R ι M (i + s) ∘ₗ f i

/-- The shift sends `x`, placed in summand `i`, to `f i x`, placed in summand `i + s`. -/
@[simp]
theorem shiftLinearMap_lof (s : ι) (f : ∀ i, M i →ₗ[R] M (i + s)) (i : ι) (x : M i) :
    shiftLinearMap s f (lof R ι M i x) = lof R ι M (i + s) (f i x) :=
  toModule_lof _ _ _

/-- **Naturality of the shift.** Summandwise maps `g i : M i → N i` with
`g (i + s) ∘ f i = f' i ∘ g i` commute with the shifts along `f` and `f'`. -/
theorem lmap_shiftLinearMap (s : ι) {f : ∀ i, M i →ₗ[R] M (i + s)}
    {f' : ∀ i, N i →ₗ[R] N (i + s)} {g : ∀ i, M i →ₗ[R] N i}
    (h : ∀ i x, g (i + s) (f i x) = f' i (g i x)) (x : ⨁ i, M i) :
    lmap g (shiftLinearMap s f x) = shiftLinearMap s f' (lmap g x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [← lof_eq_of R, shiftLinearMap_lof, lmap_lof, lmap_lof, shiftLinearMap_lof, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end DirectSum
