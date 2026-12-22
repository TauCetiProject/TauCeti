/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight

/-!
# Members of the finitely supported antidiagonal

The members of `s.finsuppAntidiag n` are the finitely supported functions of degree
`Finsupp.degree f = n` supported in `s`; for natural-number values, these are the monomials of
degree `n` in the variables of `s`. For `i ∈ s`, the function `Finsupp.single i n` is one of them,
so this antidiagonal is nonempty when `s` is.

## Main results

* `Finset.mem_finsuppAntidiag_iff_degree`: `f ∈ s.finsuppAntidiag n` exactly when `f` has degree
  `n` and is supported in `s`.
* `Finset.single_mem_finsuppAntidiag`: `Finsupp.single i n ∈ s.finsuppAntidiag n` for `i ∈ s`.
-/

public section

namespace Finset

/-- The members of `s.finsuppAntidiag n` are the functions of degree `n` supported in `s`. -/
theorem mem_finsuppAntidiag_iff_degree {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] {s : Finset ι} {n : μ} {f : ι →₀ μ} :
    f ∈ s.finsuppAntidiag n ↔ f.degree = n ∧ f.support ⊆ s := by
  simp only [mem_finsuppAntidiag', Finsupp.sum, Finsupp.degree_apply]

/-- For `i ∈ s`, the function `Finsupp.single i n` is supported in `s` with sum `n`, so it lies in
`s.finsuppAntidiag n`. -/
theorem single_mem_finsuppAntidiag {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] (s : Finset ι) {i : ι} (hi : i ∈ s) (n : μ) :
    Finsupp.single i n ∈ s.finsuppAntidiag n :=
  mem_finsuppAntidiag.2 ⟨by simp [Finsupp.single_apply, hi],
    Finsupp.support_single_subset.trans (singleton_subset_iff.2 hi)⟩

end Finset
