/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Products over a finite set and its complement

For a point `x` of `R^ι`, with `ι` finite, the products `∏_{i ∈ s} x i · ∏_{i ∉ s} (1 - x i)` are
the weights of the vertices `1_s`, `s ⊆ ι`, in the multilinear interpolation on the unit cube.

## Main results

* `Finset.prod_mul_prod_compl_eq_prod_ite`, `Finset.sum_add_sum_compl_eq_sum_ite`: a product over
  `s` times a product over `sᶜ`, as one product over the index type, and the same for sums.
* `Finset.prod_indicator_mul_prod_compl_eq_ite`: the weight of `1_s` at the vertex `1_t` is `1` if
  `t = s` and `0` otherwise.
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product over `s` times a product over its complement, as one product over the index type. -/
@[to_additive /-- A sum over `s` plus a sum over its complement, as one sum over the index
type. -/]
theorem prod_mul_prod_compl_eq_prod_ite {M : Type*} [CommMonoid M] (s : Finset ι) (a b : ι → M) :
    (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i = ∏ i, if i ∈ s then a i else b i := by
  simp [prod_ite, compl_eq_univ_sdiff, sdiff_eq_filter]

/-- The product weight of the vertex `1_s` at the vertex `1_t` is `1` if `t = s` and `0`
otherwise. -/
theorem prod_indicator_mul_prod_compl_eq_ite {R : Type*} [CommRing R] (s t : Finset ι) :
    (∏ i ∈ s, (t : Set ι).indicator (1 : ι → R) i) *
      ∏ i ∈ sᶜ, (1 - (t : Set ι).indicator (1 : ι → R) i) = if t = s then 1 else 0 := by
  have h (i : ι) : (if i ∈ s then (t : Set ι).indicator (1 : ι → R) i
      else 1 - (t : Set ι).indicator (1 : ι → R) i) = if i ∈ t ↔ i ∈ s then 1 else 0 := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  simp_rw [prod_mul_prod_compl_eq_prod_ite, h, Fintype.prod_boole, ← Finset.ext_iff]

end Finset
