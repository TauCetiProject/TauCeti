/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PropertyCounts
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Determinant

/-!
# The determinantal sieve

Let each object carry a finite set of natural numbers as its properties, and suppose that the
weight `atMostWeight P w Y` of the objects with no property outside `Y` factors along the gaps of
the cut sequence `(s₀, …, s_{k+1}) = (0, y₁, …, y_k, n)` of `Y`, as
`c * e s₀ s₁ * ⋯ * e s_k s_{k+1}`. Inclusion–exclusion then writes the weight
`exactWeight P w T` of the objects whose set of properties is exactly `T` as a signed sum of such
products over the subsets `Y` of `T`. If `e t t = 1` and `e t t' = 0` for `t' < t` in `T`, this sum
is the expansion of a unit Hessenberg determinant: `exactWeight P w T = c * det [e sᵢ sⱼ₊₁]`, with
`(s₀, …)` the cut sequence of `T` (`TauCeti.exactWeight_eq_mul_det`).

The motivating example is the descent set of a permutation of `{1, …, n}`: the number of
permutations whose descents lie in `Y` is a multinomial coefficient, a product of binomial
coefficients along the gaps of `Y`, so the number of permutations with a given descent set is a
determinant of binomial coefficients.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §2.2, Proposition 2.2.6 and Example 2.2.4.
* C. Defant, *EnumerativeCombinatorics*, a formalization of Stanley's book in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0): the statement and proof of
  `TauCeti.exactWeight_eq_mul_det` are adapted from
  `EnumerativeCombinatorics.weightExact_eq_mul_det` in
  `EnumerativeCombinatorics/InclusionExclusion/Determinant.lean`.
-/

public section

open Finset

namespace TauCeti

/-- **The determinantal sieve** (Stanley, Proposition 2.2.6). Let `T` be a finite set of natural
numbers, and let `e t t = 1` and `e t t' = 0` for `t' < t`, where `t` and `t'` are in `T`. If, for
every `Y ⊆ T`, the weight of the objects with no property outside `Y` is `c` times the product of
the values of `e` at consecutive terms of the cut sequence of `Y` from `0` to `n`, then the weight
of the objects whose set of properties is exactly `T` is `c` times the determinant of the matrix
`[e sᵢ sⱼ₊₁]`, with `s` the cut sequence of `T`. -/
theorem exactWeight_eq_mul_det {A R : Type*} [Fintype A] [CommRing R] (P : A → Finset ℕ)
    (w : A → R) (T : Finset ℕ) (n : ℕ) (c : R) (e : ℕ → ℕ → R) (h1 : ∀ t ∈ T, e t t = 1)
    (h0 : ∀ t ∈ T, ∀ t' ∈ T, t' < t → e t t' = 0)
    (hw : ∀ Y ⊆ T, atMostWeight P w Y =
      c * ∏ i : Fin (#Y + 1), e (Y.cutSeq n i.castSucc) (Y.cutSeq n i.succ)) :
    exactWeight P w T =
      c * (Matrix.of fun i j : Fin (#T + 1) =>
        e (T.cutSeq n i.castSucc) (T.cutSeq n j.succ)).det := by
  rw [T.det_cutSeq_eq_sum_powerset_of_eq_one n e h1 h0, exactWeight_eq_sum_subset, mul_sum]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [hw Y (mem_powerset.1 hY), zsmul_eq_mul]
  push_cast
  ring

end TauCeti
