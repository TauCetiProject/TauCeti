/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Interval
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Hom.Set

/-!
# The Möbius function and the zeta polynomial of the lattice of finite sets

In the lattice `Finset α` of finite subsets of a type, ordered by inclusion, the Möbius function is
`μ(s, t) = (-1) ^ #(t \ s)` for `s ⊆ t` (`Finset.mu_eq_neg_one_pow_card_sdiff`). The interval
`[s, t]` consists of the sets `s ∪ u` for `u ⊆ t \ s`, and the alternating sum of `(-1) ^ #u` over
the subsets `u` of a nonempty finite set vanishes, so `(s, t) ↦ (-1) ^ #(t \ s)` is a left inverse
of the zeta function.

This is the Möbius function of a boolean algebra; through the invariance of the Möbius function
under isomorphisms of intervals it evaluates `μ` on every interval isomorphic to the lattice of
subsets of a finite set (`OrderIso.mu_eq_neg_one_pow_card`).

The number of `m`-step multichains from `s` to `t ⊇ s` is `m ^ #(t \ s)`
(`Finset.numMultichains_eq_pow_card_sdiff`): each element of `t \ s` enters the multichain at one of
its `m` steps. Hence the zeta polynomial of the pair is `X ^ #(t \ s)`
(`Finset.zetaPoly_eq_X_pow_card_sdiff`). In any preorder, an interval `[a, b]` isomorphic
to the lattice of subsets of a finite type `α` has `m ^ #α` multichains with `m` steps from `a` to
`b` (`OrderIso.numMultichains_eq_pow_card`), and in a partial order the zeta polynomial of the pair
is `X ^ #α` (`OrderIso.zetaPoly_eq_X_pow_card`).

The number of chains of length `k` from `s` to `t ⊇ s` is `k!` times the Stirling number of the
second kind `S(#(t \ s), k)` (`Finset.numChains_eq_factorial_mul_stirlingSecond_card_sdiff`): such
a chain is an ordered partition of `t \ s` into `k` blocks. Correspondingly, an interval isomorphic
to the lattice of subsets of a finite type `α` has `k! S(#α, k)` chains of length `k` between its
ends (`OrderIso.numChains_eq_factorial_mul_stirlingSecond_card`).

## Main results

* `Finset.mu_eq_neg_one_pow_card_sdiff`: `μ(s, t) = (-1) ^ #(t \ s)` for finite sets `s ⊆ t`.
* `OrderIso.mu_eq_neg_one_pow_card`: if `[a, b]` is isomorphic to the lattice of subsets of a set
  with `k` elements, then `μ(a, b) = (-1) ^ k`.
* `Finset.numMultichains_eq_pow_card_sdiff`, `Finset.zetaPoly_eq_X_pow_card_sdiff`: the number of
  `m`-step multichains from `s` to `t` is `m ^ #(t \ s)`, and the zeta polynomial is
  `X ^ #(t \ s)`.
* `Finset.numChains_eq_factorial_mul_stirlingSecond_card_sdiff`: the number of chains of length `k`
  from `s` to `t` is `k! S(#(t \ s), k)`.
* `OrderIso.numMultichains_eq_pow_card`: the number of `m`-step multichains in an interval
  isomorphic to the lattice of subsets of a finite type.
* `OrderIso.zetaPoly_eq_X_pow_card`: the zeta polynomial of an interval isomorphic to the lattice
  of subsets of a finite type `α` is `X ^ #α`.
* `OrderIso.numChains_eq_factorial_mul_stirlingSecond_card`: the number of chains of length `k`
  between the ends of an interval isomorphic to the lattice of subsets of a finite type.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Examples 3.8.3, 3.12.2
  and 3.18.9, and (3.18).
* C. Defant, [*EnumerativeCombinatorics*](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean` (`numMultichains_finset`,
  `zetaPolynomial_finset`), for the multichain count and the zeta polynomial; and
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean` (Apache-2.0), from whose
  `mu_eq_neg_one_pow_of_orderIso_finset` the theorem `OrderIso.mu_eq_neg_one_pow_card` is adapted.
-/

public section

open Finset IncidenceAlgebra Polynomial TauCeti

namespace TauCeti

/-- If the zeta polynomial of the pair `a, b` is `X ^ n`, then the number of chains of length `k`
from `a` to `b` is `k! S(n, k)`. -/
private theorem numChains_eq_of_zetaPoly_eq_X_pow {P : Type*} [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] {a b : P} {n : ℕ} (h : zetaPoly a b = X ^ n) (k : ℕ) :
    numChains k a b = k.factorial * Nat.stirlingSecond n k := by
  have hk := fwdDiff_iter_eval_zetaPoly k a b
  simp_rw [h, eval_pow, eval_X, fwdDiff_iter_pow_apply_zero] at hk
  exact_mod_cast hk.symm

end TauCeti

namespace Finset

variable {α : Type*} [DecidableEq α] {s t : Finset α}

/-- The Möbius function of the lattice of finite subsets of `α`: for `s ⊆ t`,
`μ(s, t) = (-1) ^ #(t \ s)`. -/
theorem mu_eq_neg_one_pow_card_sdiff {𝕜 : Type*} [Ring 𝕜] (h : s ⊆ t) :
    mu 𝕜 s t = (-1) ^ #(t \ s) := by
  -- The function `(s, t) ↦ (-1) ^ #(t \ s)` on `s ⊆ t` is a left inverse of `zeta`, hence `mu`.
  let f : IncidenceAlgebra 𝕜 (Finset α) :=
    ⟨fun s t => if s ⊆ t then (-1) ^ #(t \ s) else 0, fun _ _ h => ite_eq_right h⟩
  have hf_apply : ∀ s t, f s t = if s ⊆ t then (-1) ^ #(t \ s) else 0 := fun _ _ => rfl
  have hf : f * zeta 𝕜 = 1 := by
    ext s t hst
    have hsum : ∑ u ∈ Icc s t, f s u * zeta 𝕜 u t = ∑ u ∈ (t \ s).powerset, (-1 : 𝕜) ^ #u := by
      rw [sum_Icc_eq_sum_powerset_sdiff hst]
      refine sum_congr rfl fun u hu => ?_
      have hu := mem_powerset.1 hu
      rw [hf_apply, ite_eq_left subset_union_left, zeta_apply,
        ite_eq_left (union_subset hst (hu.trans sdiff_subset)), mul_one,
        union_sdiff_cancel_left (disjoint_sdiff.mono_right hu)]
    have halt := congrArg (Int.cast : ℤ → 𝕜) (sum_powerset_neg_one_pow_card (x := t \ s))
    push_cast at halt
    rw [IncidenceAlgebra.mul_apply, hsum, halt, IncidenceAlgebra.one_apply]
    exact if_congr (sdiff_eq_empty_iff_subset.trans ⟨hst.antisymm, fun h => h ▸ subset_rfl⟩) rfl rfl
  rw [← left_inv_eq_right_inv hf zeta_mul_mu, hf_apply, ite_eq_left h]

/-- The number of `m`-step multichains from `s` to `t` in the lattice of finite subsets of `α` is
`m ^ #(t \ s)` for `s ⊆ t`. -/
theorem numMultichains_eq_pow_card_sdiff (h : s ⊆ t) (m : ℕ) :
    numMultichains m s t = m ^ #(t \ s) := by
  induction m generalizing s with
  | zero =>
    rw [numMultichains_zero, zero_pow_eq]
    exact if_congr (card_eq_zero.trans
      (sdiff_eq_empty_iff_subset.trans (show s ≤ t from h).ge_iff_eq)).symm rfl rfl
  | succ m ih =>
    rw [numMultichains_succ, sum_Icc_eq_sum_powerset_sdiff h, add_comm m 1,
      ← sum_pow_mul_eq_add_pow]
    refine sum_congr rfl fun u hu => ?_
    have hu := mem_powerset.1 hu
    rw [ih (union_subset h (hu.trans sdiff_subset)), one_pow, one_mul,
      sdiff_union_distrib, ← sdiff_sdiff_left', card_sdiff_of_subset hu]

/-- The zeta polynomial of a pair `s ⊆ t` in the lattice of finite subsets of `α` is
`X ^ #(t \ s)`. -/
theorem zetaPoly_eq_X_pow_card_sdiff (h : s ⊆ t) : zetaPoly s t = X ^ #(t \ s) := by
  refine eq_of_infinite_eval_eq _ _ <| (Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨m, rfl⟩
  simp [eval_natCast_zetaPoly_eq_numMultichains, numMultichains_eq_pow_card_sdiff h]

/-- The number of chains `s = u₀ ⊂ u₁ ⊂ ⋯ ⊂ uₖ = t` of length `k` from `s` to `t` in the lattice of
finite subsets of `α` is `k! S(n, k)` for `s ⊆ t` with `n = #(t \ s)`, where `S(n, k)` is the
Stirling number of the second kind. -/
theorem numChains_eq_factorial_mul_stirlingSecond_card_sdiff (h : s ⊆ t) (k : ℕ) :
    numChains k s t = k.factorial * Nat.stirlingSecond #(t \ s) k :=
  numChains_eq_of_zetaPoly_eq_X_pow (zetaPoly_eq_X_pow_card_sdiff h) k

end Finset

/-- *The Möbius function of a boolean interval*: if the interval `[a, b]` is isomorphic to the
lattice of subsets of a type `β` with `k` elements, then `μ(a, b) = (-1) ^ k`. -/
theorem OrderIso.mu_eq_neg_one_pow_card {𝕜 α β : Type*} [Ring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [Fintype β] {a b : α} (e : Set.Icc a b ≃o Finset β) :
    mu 𝕜 a b = (-1) ^ Fintype.card β := by
  classical
  let e' : Finset β ≃o Set.Icc (⊥ : Finset β) ⊤ :=
    OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm)
  rw [(e.trans e').mu_eq_mu_of_Icc, Finset.mu_eq_neg_one_pow_card_sdiff bot_le, bot_eq_empty,
    sdiff_empty, top_eq_univ, card_univ]

/-- If the interval `[a, b]` of a preorder is isomorphic to the lattice of subsets of a finite type
`α`, then the number of `m`-step multichains from `a` to `b` is `m ^ #α`. -/
theorem OrderIso.numMultichains_eq_pow_card {α P : Type*} [Fintype α] [Preorder P]
    {a b : P} (e : Set.Icc a b ≃o Finset α) (m : ℕ) :
    numMultichains m a b = m ^ Fintype.card α := by
  classical
  obtain ⟨f, hf, rfl, rfl⟩ := e.exists_orderEmbedding_range_eq_Icc
  rw [f.numMultichains_map (hf ▸ Set.ordConnected_Icc),
    Finset.numMultichains_eq_pow_card_sdiff bot_le]
  simp

/-- If the interval `[a, b]` of a locally finite partial order is isomorphic to the lattice of
subsets of a finite type `α`, then the zeta polynomial of the pair `a, b` is `X ^ #α`. -/
theorem OrderIso.zetaPoly_eq_X_pow_card {α P : Type*} [Fintype α] [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] {a b : P} (e : Set.Icc a b ≃o Finset α) :
    zetaPoly a b = X ^ Fintype.card α := by
  refine eq_of_infinite_eval_eq _ _ <| (Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨m, rfl⟩
  simp [eval_natCast_zetaPoly_eq_numMultichains, e.numMultichains_eq_pow_card]

/-- If the interval `[a, b]` of a locally finite partial order is isomorphic to the lattice of
subsets of a type `α` with `n` elements, then the number of chains of length `k` from `a` to `b` is
`k! S(n, k)`, where `S(n, k)` is the Stirling number of the second kind. -/
theorem OrderIso.numChains_eq_factorial_mul_stirlingSecond_card {α P : Type*} [Fintype α]
    [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] {a b : P}
    (e : Set.Icc a b ≃o Finset α) (k : ℕ) :
    numChains k a b = k.factorial * Nat.stirlingSecond (Fintype.card α) k :=
  numChains_eq_of_zetaPoly_eq_X_pow e.zetaPoly_eq_X_pow_card k
