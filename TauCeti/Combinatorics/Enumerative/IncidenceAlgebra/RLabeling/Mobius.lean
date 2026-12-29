/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine

/-!
# Möbius function of a finite graded poset with an R-labeling

For a finite graded bounded poset `P` of rank `n = grade ℕ (⊤ : P)`, combining the flag h-vector
formula `(-1)^n μ(⊥, ⊤) = flagH P (Ioo 0 n)` (`TauCeti.neg_one_pow_mul_mu_eq_flagH_Ioo` in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains`) with the R-labeling theorem
(`TauCeti.flagH_eq_numChainsWithDescents`) shows that for any R-labeling of `P`, `(-1)^n μ(⊥, ⊤)`
counts the maximal chains with strictly decreasing labels
(`TauCeti.neg_one_pow_mul_mu_eq_numChainsWithDescents`).

## Main results

* `TauCeti.neg_one_pow_mul_mu_eq_numChainsWithDescents`: for an R-labeling, `(-1)^n μ(⊥, ⊤)`
  counts the maximal chains with descent set `{1, …, n - 1}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.14, Theorem 3.14.2.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section DescentChains

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [DecidableEq P] [GradeMinOrder ℕ P]
  [LocallyFiniteOrder P]

/-- For an R-labeling of a poset of rank `n`, `(-1)^n μ(⊥, ⊤)` is the number of maximal
chains with (shifted) descent set `{1, …, n - 1}`. -/
theorem neg_one_pow_mul_mu_eq_numChainsWithDescents [Finite P] {lab : P → P → ℤ}
    (hlab : IsRLabeling P lab) :
    (-1) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ =
      numChainsWithDescents P lab (Ioo 0 (grade ℕ (⊤ : P))) := by
  rw [neg_one_pow_mul_mu_eq_flagH_Ioo, flagH_eq_numChainsWithDescents P hlab (Subset.refl _)]

end DescentChains

end TauCeti
