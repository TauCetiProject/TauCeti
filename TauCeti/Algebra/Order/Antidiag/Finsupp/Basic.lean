/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight

/-!
# Single functions in the finitely supported antidiagonal

For `i ∈ s`, the function `Finsupp.single i n` is supported in `s` and has sum `n`, so it is an
element of `s.finsuppAntidiag n`. In particular this antidiagonal is nonempty when `s` is.

## Main results

* `Finset.single_mem_finsuppAntidiag`: `Finsupp.single i n ∈ s.finsuppAntidiag n` for `i ∈ s`.
* `Finset.mem_finsuppAntidiag_univ`: over a finite type, `univ.finsuppAntidiag d` consists of the
  exponent vectors of total degree `d`.
-/

public section

namespace Finset

/-- For `i ∈ s`, the function `Finsupp.single i n` is supported in `s` with sum `n`, so it lies in
`s.finsuppAntidiag n`. -/
theorem single_mem_finsuppAntidiag {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] (s : Finset ι) {i : ι} (hi : i ∈ s) (n : μ) :
    Finsupp.single i n ∈ s.finsuppAntidiag n :=
  mem_finsuppAntidiag.2 ⟨by simp [Finsupp.single_apply, hi],
    Finsupp.support_single_subset.trans (singleton_subset_iff.2 hi)⟩

/-- Over a finite set of variables, `univ.finsuppAntidiag d` is the finset of monomials of degree
`d`. -/
theorem mem_finsuppAntidiag_univ {σ : Type*} [Fintype σ] [DecidableEq σ] {u : σ →₀ ℕ} {d : ℕ} :
    u ∈ (univ : Finset σ).finsuppAntidiag d ↔ u.degree = d := by
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]

end Finset
