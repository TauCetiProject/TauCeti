/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Defs

/-!
# Reflecting an integer interval onto an initial segment of the natural numbers

For an integer `c` and a natural number `N`, the reflection `a ↦ c - a` carries the integer
interval `[c - N, c]` onto `{0, …, N}`. `Finset.filterIccSubEquivFilterRange` is this bijection,
restricted to the integers satisfying a predicate `p` on one side and to the natural numbers `j`
with `p (c - j)` on the other. With `p` a residue condition, it reindexes a sum over the degrees
`c - j` of a graded object concentrated in the degrees `0, …, N` by those degrees `j`. Without a
predicate, `Finset.sum_Icc_sub_eq_sum_range` reindexes a sum over `[c - N, c]` along `j ↦ c - j`.
-/

public section

namespace Finset

variable (c : ℤ) (N : ℕ) (p : ℤ → Prop) [DecidablePred p]

/-- **Reflection of an integer interval.** The map `a ↦ (c - a).toNat` is a bijection from the
integers of `[c - N, c]` satisfying `p` onto the natural numbers `j ≤ N` with `p (c - j)`, with
inverse `j ↦ c - j`. -/
@[expose] def filterIccSubEquivFilterRange :
    ({a ∈ Icc (c - N) c | p a} : Finset ℤ) ≃ ({j ∈ range (N + 1) | p (c - j)} : Finset ℕ) where
  toFun a := ⟨(c - a).toNat, by
    obtain ⟨ha, hp⟩ := mem_filter.1 a.property
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.1 ha
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rwa [show c - ((c - a).toNat : ℤ) = a by omega]⟩
  invFun j := ⟨c - j, by
    obtain ⟨hj, hp⟩ := mem_filter.1 j.property
    have := mem_range.1 hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hp⟩⟩
  left_inv a := by
    obtain ⟨-, ha₂⟩ := mem_Icc.1 (mem_filter.1 a.property).1
    exact Subtype.ext (by dsimp only; omega)
  right_inv j := Subtype.ext (by dsimp only; omega)

/-- **Reflection of a product over an integer interval.** The product over the integers of
`[c - N, c]` is the product over `j ≤ N` of the factors at `c - j`. -/
@[to_additive /-- **Reflection of a sum over an integer interval.** The sum over the integers of
`[c - N, c]` is the sum over `j ≤ N` of the terms at `c - j`. -/]
theorem prod_Icc_sub_eq_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) :
    ∏ a ∈ Icc (c - N) c, f a = ∏ j ∈ range (N + 1), f (c - j) :=
  prod_nbij' (fun a ↦ (c - a).toNat) (fun j ↦ c - j)
    (fun a ha ↦ mem_range.2 (by have := mem_Icc.1 ha; omega))
    (fun j hj ↦ mem_Icc.2 (by have := mem_range.1 hj; omega))
    (fun a ha ↦ by have := mem_Icc.1 ha; omega) (fun j _ ↦ by omega)
    fun a ha ↦ congrArg f (by have := mem_Icc.1 ha; omega)

variable {c N p}

/-- `Finset.filterIccSubEquivFilterRange` sends `a` to `(c - a).toNat`. -/
@[simp]
theorem coe_filterIccSubEquivFilterRange_apply (a : ({a ∈ Icc (c - N) c | p a} : Finset ℤ)) :
    (filterIccSubEquivFilterRange c N p a : ℕ) = (c - a).toNat :=
  rfl

/-- The inverse of `Finset.filterIccSubEquivFilterRange` sends `j` to `c - j`. -/
@[simp]
theorem coe_filterIccSubEquivFilterRange_symm_apply
    (j : ({j ∈ range (N + 1) | p (c - j)} : Finset ℕ)) :
    ((filterIccSubEquivFilterRange c N p).symm j : ℤ) = c - j :=
  rfl

end Finset
