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

For a sequence of modules `M 0 → M 1 → ⋯`, the direct limit is the cokernel of `id - shift` on
`⨁ i, M i`, where the shift by `1` uses the transition maps. This file proves that `id - shift` is
injective, which is the first half of that presentation.

## Main definitions

* `DirectSum.shiftLinearMap`: the endomorphism of `⨁ i, M i` given by `f i : M i → M (i + s)`.

## Main results

* `DirectSum.shiftLinearMap_lof`: the shift on a single summand.
* `DirectSum.shiftLinearMap_apply_add`, `DirectSum.shiftLinearMap_apply_of_forall_ne`: the
  components of a shifted element.
* `DirectSum.shiftLinearMap_shiftLinearMap_eq_zero`: two shifts compose to zero if the maps on the
  summands do.
* `DirectSum.id_sub_shiftLinearMap_injective`: for a sequence of modules, `id - shift` is injective.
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

/-- The component of a shifted element at `i + s` is the image under `f i` of the component at
`i`. -/
@[simp]
theorem shiftLinearMap_apply_add [IsRightCancelAdd ι] (s : ι) (f : ∀ i, M i →ₗ[R] M (i + s))
    (x : ⨁ i, M i) (i : ι) : shiftLinearMap s f x (i + s) = f i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [← lof_eq_of R, shiftLinearMap_lof, lof_eq_of, lof_eq_of]
    by_cases h : i = j
    · subst h
      rw [of_eq_same, of_eq_same]
    · rw [of_eq_of_ne _ _ _ (mt add_right_cancel h), of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]

/-- The component of a shifted element is zero at an index that is not of the form `i + s`. -/
theorem shiftLinearMap_apply_of_forall_ne (s : ι) (f : ∀ i, M i →ₗ[R] M (i + s)) (x : ⨁ i, M i)
    {j : ι} (hj : ∀ i, i + s ≠ j) : shiftLinearMap s f x j = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [← lof_eq_of R, shiftLinearMap_lof, lof_eq_of, of_eq_of_ne _ _ _ (hj i).symm]
  | add x y hx hy => rw [map_add, add_apply, hx, hy, add_zero]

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

/-- The composition of the shifts along `f` and `g` vanishes if `g (i + s) ∘ f i = 0` for all `i`.
For instance, the shift by `1` along the differentials of a cochain complex squares to zero. -/
theorem shiftLinearMap_shiftLinearMap_eq_zero (s t : ι) {f : ∀ i, M i →ₗ[R] M (i + s)}
    {g : ∀ i, M i →ₗ[R] M (i + t)} (h : ∀ i x, g (i + s) (f i x) = 0) (x : ⨁ i, M i) :
    shiftLinearMap t g (shiftLinearMap s f x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [← lof_eq_of R, shiftLinearMap_lof, shiftLinearMap_lof, h, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- For a sequence of modules with transition maps `f i : P i → P (i + 1)`, the map `id - shift` on
`⨁ i, P i` is injective. -/
theorem id_sub_shiftLinearMap_injective {P : ℕ → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module R (P i)] (f : ∀ i, P i →ₗ[R] P (i + 1)) :
    Function.Injective ((LinearMap.id : (⨁ i, P i) →ₗ[R] ⨁ i, P i) - shiftLinearMap 1 f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hfix : x = shiftLinearMap 1 f x := sub_eq_zero.mp hx
  ext i
  induction i with
  | zero => rw [hfix, shiftLinearMap_apply_of_forall_ne 1 f x Nat.succ_ne_zero, zero_apply]
  | succ i ih => rw [hfix, shiftLinearMap_apply_add, ih, zero_apply, zero_apply, map_zero]

end DirectSum
