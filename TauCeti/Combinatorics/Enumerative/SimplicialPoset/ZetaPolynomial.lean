/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StanleyZeta
public import TauCeti.Combinatorics.Enumerative.SimplicialPoset
public import TauCeti.Order.Grade.Rank.GenFun

/-!
# The zeta polynomial of a simplicial poset

In a finite simplicial poset `P`, let `W_i` be the number of `t` such that the interval `[⊥, t]` is
isomorphic to the lattice of subsets of an `i`-element set. The number of multichains
`t₁ ≤ ⋯ ≤ t_m` of `P` is `∑_i W_i m^i`, and Stanley's zeta polynomial `Z(P, x)` takes the same value
at `m + 1` for `m ≥ 1`. Hence `Z(P, x) = ∑_i W_i (x - 1)^i`. Since `W_i` is also the number of
elements of rank `i`, this says that `Z(P, x)` is the rank-generating function of `P` at `x - 1`.

## Main results

* `TauCeti.IsSimplicialPoset.stanleyZeta_eq_rankGenFun_comp`: `Z(P, x) = F(P, x - 1)`, where
  `F(P, x)` is the rank-generating function of `P`.
* `TauCeti.IsSimplicialPoset.stanleyZeta_eq_sum`: `Z(P, x) = ∑_i W_i (x - 1)^i`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16,
  Proposition 3.16.2.
* C. Defant, [*EnumerativeCombinatorics*](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean`: the statements are adapted from
  `zetaPolynomial_eq_sum_numBooleanBelow` and `zetaPolynomial_comp_X_add_one`.
-/

public section

open Finset Polynomial

namespace TauCeti.IsSimplicialPoset

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- In a finite simplicial poset with a grading by `ℕ` that assigns grade `0` to `⊥`, Stanley's zeta
polynomial is the rank-generating function evaluated at `X - 1`. -/
theorem stanleyZeta_eq_rankGenFun_comp [Fintype P] [GradeMinOrder ℕ P]
    (hP : IsSimplicialPoset P) : stanleyZeta P = (rankGenFun ℚ P).comp (X - 1) :=
  stanleyZeta_eq_comp_X_sub_one <| .of_forall fun m => by
    simp [eval_rankGenFun, hP.natCard_monotone_fin_eq_sum_pow_grade]

/-- Stanley's zeta polynomial of a simplicial poset `P` is `∑_i W_i (X - 1)^i`, where `W_i` is
the number of `t` such that `[⊥, t]` is isomorphic to `Finset (Fin i)`. The sum stops at the
cardinality of `P` because `W_i = 0` for every `i ≥ #P`. For infinite `P` both sides are `0` by
convention. -/
theorem stanleyZeta_eq_sum (hP : IsSimplicialPoset P) :
    stanleyZeta P = ∑ i ∈ range (Nat.card P),
      (Nat.card {t : P // Nonempty (Set.Icc ⊥ t ≃o Finset (Fin i))} : ℚ[X]) * (X - 1) ^ i := by
  cases finite_or_infinite P
  · rw [stanleyZeta_eq_comp_X_sub_one (p := ∑ i ∈ range (Nat.card P),
      (Nat.card {t : P // Nonempty (Set.Icc ⊥ t ≃o Finset (Fin i))} : ℚ[X]) * X ^ i)
      (.of_forall fun m => by simp [eval_finsetSum, hP.natCard_monotone_fin_eq_sum])]
    simp
  · simp

end TauCeti.IsSimplicialPoset
