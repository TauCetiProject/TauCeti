/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Replacing one factor of a product indexed by `Option ι`

The sum `∑ₒ D o ∏_{o' ≠ o} A o'` over `o : Option ι`, which replaces one entry of a product at a
time, splits into the term at `none` and `A none` times the corresponding sum over `ι`
(`Fintype.sum_mul_prod_erase_option`). It is the `Option` counterpart of
`Fin.sum_mul_prod_erase_succ`, and is how the right side of a Moser product estimate for a
multilinear map `B(a, b₁, …, bᵣ)` splits into the term for the coefficient `a` and the terms for
the arguments `bₗ`.

## Main results

* `Fintype.sum_mul_prod_erase_option`: splitting off the index `none`.
-/

public section

namespace Fintype

/-- Splitting off the index `none` in `∑ₒ D o ∏_{o' ≠ o} A o'`, the sum over `o` of the product of
`A` with its entry at `o` replaced by `D o`. -/
theorem sum_mul_prod_erase_option {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A D : Option ι → R) :
    ∑ o, D o * ∏ o' ∈ Finset.univ.erase o, A o' =
      D none * ∏ l, A (some l) +
        A none * ∑ l, D (some l) * ∏ l' ∈ Finset.univ.erase l, A (some l') := by
  -- `D o ∏_{o' ≠ o} A o'` is the product of `A` with its value at `o` replaced by `D o`.
  have hupd (o : Option ι) :
      D o * ∏ o' ∈ Finset.univ.erase o, A o' = ∏ o', Function.update A o (D o) o' := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ o), Finset.sdiff_singleton_eq_erase]
  have hupd' (l : ι) : D (some l) * ∏ l' ∈ Finset.univ.erase l, A (some l') =
      ∏ l', Function.update (fun l' ↦ A (some l')) l (D (some l)) l' := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ l), Finset.sdiff_singleton_eq_erase]
  rw [Finset.sum_congr rfl fun o _ ↦ hupd o, sum_option, prod_option, Function.update_self,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg (D none * ·) (Finset.prod_congr rfl fun l _ ↦
    Function.update_of_ne (Option.some_ne_none l) _ _)) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [prod_option, Function.update_of_ne (Option.some_ne_none l).symm, hupd']
  congr 1
  refine Finset.prod_congr rfl fun l' _ ↦ ?_
  rcases eq_or_ne l' l with rfl | h
  · simp
  · rw [Function.update_of_ne h, Function.update_of_ne ((Option.some_injective _).ne h)]

end Fintype
