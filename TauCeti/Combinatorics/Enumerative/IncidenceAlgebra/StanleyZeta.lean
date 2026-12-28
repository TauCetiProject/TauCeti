/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.KrullDimension
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
import Mathlib.Order.WithBotTop
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.OpenInterval
import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Order.KrullDimension

/-!
# Stanley's zeta polynomial of a finite poset

For a finite partial order `P`, let `b_{k+2} = TauCeti.chainCount P (k + 1)` be the number of
chains of `P` with `k + 1` elements. *Stanley's zeta polynomial* of `P` is
`Z(P, x) = ∑_{k < #P} b_{k+2} (x - 2 choose k) ∈ ℚ[x]` (`TauCeti.stanleyZeta`). For every integer
`n ≥ 2`, its value `Z(P, n)` is the number of multichains `t₁ ≤ ⋯ ≤ t_{n-1}` of `P`.

It differs from the zeta polynomial `Z(a, b; x)` of a pair of elements (`TauCeti.zetaPoly`) in the
multichains it counts: those of `Z(a, b; x)` have fixed ends `a` and `b`, those of `Z(P, x)` have
free ends. Sorting multichains by their ends gives `Z(P, x) = ∑_{a, b} Z(a, b; x - 2)`. If `P` has a
least element `⊥` and a greatest element `⊤`, then also `Z(P, x) = Z(⊥, ⊤; x)`.

## Main definitions

* `TauCeti.stanleyZeta P`: Stanley's zeta polynomial of `P`.

## Main results

* `TauCeti.stanleyZeta_eq_sum_sum_zetaPoly`: `Z(P, x) = ∑_{a, b} Z(a, b; x - 2)`.
* `TauCeti.eval_natCast_stanleyZeta`: for `n ≥ 2`, `Z(P, n)` is the number of multichains
  `t₁ ≤ ⋯ ≤ t_{n-1}` of `P`; in particular `Z(P, 2) = #P` (`TauCeti.eval_two_stanleyZeta`).
* `TauCeti.eval_one_stanleyZeta`: `Z(P, 1) = 1 + μ(⊥, ⊤)`, with `μ` the Möbius function of
  `WithBot (WithTop P)`.
* `TauCeti.fwdDiff_iter_eval_stanleyZeta`: the `i`-th forward difference of `Z(P, ·)` at `2` is
  `b_{i+2}`.
* `TauCeti.natDegree_stanleyZeta`, `TauCeti.leadingCoeff_stanleyZeta`: for nonempty `P`, `Z(P, x)`
  has degree `d = Order.krullDim P` and leading coefficient `b_{d+2} / d!`.
* `TauCeti.stanleyZeta_eq_zetaPoly`, `TauCeti.eval_intCast_stanleyZeta`: for bounded `P`,
  `Z(P, x) = Z(⊥, ⊤; x)`, and `Z(P, n) = ζ^n(⊥, ⊤)` for every integer `n`.
* `TauCeti.stanleyZeta_eq_comp_X_sub_one`: `Z(P, x) = p(x - 1)` for every polynomial `p` whose value
  at each large `m : ℕ` is the number of multichains `t₁ ≤ ⋯ ≤ t_m` of `P`.
* `TauCeti.stanleyZeta_finset`: for the subsets of an `n`-element type, `Z(P, x) = x ^ n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.12, (3.51),
  Proposition 3.12.1 and Example 3.12.2.
* The definition, the main statements, and the proofs of the forward-difference formula and of the
  comparison with `Z(⊥, ⊤; x)` are adapted from
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `zetaPolynomial` in
  `EnumerativeCombinatorics/Definitions.lean`, and `eval_zetaPolynomial`,
  `fwdDiff_iter_eval_zetaPolynomial`, `natDegree_zetaPolynomial`,
  `leadingCoeff_zetaPolynomial`, `eval_two_zetaPolynomial`, `eval_one_zetaPolynomial`,
  `eval_zetaPolynomial_eq_zetaUnit_zpow`, `eval_neg_one_zetaPolynomial`,
  `eval_zero_zetaPolynomial`, `eval_one_zetaPolynomial_of_boundedOrder` and
  `zetaPolynomial_finset` in
  `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean`. The comparison of values in
  `TauCeti.stanleyZeta_eq_comp_X_sub_one` is adapted from `IsSimplicial.zetaPolynomial_eq_sum` in
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean`.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

section StanleyZeta

variable (P : Type*) [PartialOrder P]

/-- *Stanley's zeta polynomial* of a finite poset `P`:
`Z(P, x) = ∑_{k < #P} b_{k+2} (x - 2 choose k)`, where `b_{k+2} = chainCount P (k + 1)` is the
number of chains of `P` with `k + 1` elements. It is `0` for infinite `P`. -/
noncomputable def stanleyZeta : ℚ[X] :=
  ∑ k ∈ range (Nat.card P), (chainCount P (k + 1) : ℚ[X]) * Ring.choose (X - 2 : ℚ[X]) k

/-- Stanley's zeta polynomial in terms of the numbers of chains of `P`. -/
theorem stanleyZeta_def :
    stanleyZeta P =
      ∑ k ∈ range (Nat.card P), (chainCount P (k + 1) : ℚ[X]) * Ring.choose (X - 2 : ℚ[X]) k :=
  (rfl)

/-- Stanley's zeta polynomial of the empty poset is `0`. -/
@[simp]
theorem stanleyZeta_of_isEmpty [IsEmpty P] : stanleyZeta P = 0 := by
  simp [stanleyZeta]

/-- Stanley's zeta polynomial of an infinite poset is `0` by convention. -/
@[simp]
theorem stanleyZeta_of_infinite [Infinite P] : stanleyZeta P = 0 := by
  simp [stanleyZeta]

/-- The value of Stanley's zeta polynomial at `r` is `∑_k b_{k+2} (r - 2 choose k)`. -/
theorem eval_stanleyZeta (r : ℚ) :
    (stanleyZeta P).eval r =
      ∑ k ∈ range (Nat.card P), Ring.choose (r - 2) k * chainCount P (k + 1) := by
  rw [stanleyZeta, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_natCast, ← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, mul_comm]
  simp

variable {P} in
/-- Isomorphic posets have the same zeta polynomial. -/
theorem _root_.OrderIso.stanleyZeta_eq {Q : Type*} [PartialOrder Q] (e : P ≃o Q) :
    stanleyZeta P = stanleyZeta Q := by
  simp_rw [stanleyZeta, e.chainCount_eq, Nat.card_congr e.toEquiv]

/-- Stanley's zeta polynomial is the sum of the zeta polynomials of the pairs of elements of `P`,
shifted by `2`: `Z(P, x) = ∑_{a, b} Z(a, b; x - 2)`. -/
theorem stanleyZeta_eq_sum_sum_zetaPoly [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] :
    stanleyZeta P = ∑ a : P, ∑ b : P, (zetaPoly a b).comp (X - 2) := by
  have h (a b : P) : (zetaPoly a b).comp (X - 2) =
      ∑ k ∈ range (Nat.card P), (numChains k a b : ℚ[X]) * Ring.choose (X - 2 : ℚ[X]) k := by
    rw [zetaPoly_eq_sum_range (Finset.card_le_natCard (Icc a b)),
      ← coe_compRingHom_apply, map_sum]
    simp_rw [map_mul, map_natCast, Ring.map_choose, coe_compRingHom_apply, X_comp]
  simp_rw [stanleyZeta, h, ← sum_sum_numChains, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-- The value `Z(P, r)` is `∑_{a, b} Z(a, b; r - 2)`. -/
private theorem eval_stanleyZeta_eq_sum_sum [Fintype P] [LocallyFiniteOrder P] [DecidableEq P]
    (r : ℚ) : (stanleyZeta P).eval r = ∑ a : P, ∑ b : P, (zetaPoly a b).eval (r - 2) := by
  simp [stanleyZeta_eq_sum_sum_zetaPoly, eval_finsetSum, eval_comp]

/-- *Values of Stanley's zeta polynomial at the integers `n ≥ 2`*: `Z(P, n)` is the number of
multichains `t₁ ≤ ⋯ ≤ t_{n-1}` of `P`. For infinite `P` both sides are `0` by convention. -/
theorem eval_natCast_stanleyZeta {n : ℕ} (hn : 2 ≤ n) :
    (stanleyZeta P).eval (n : ℚ) = Nat.card {t : Fin (n - 1) → P // Monotone t} := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm]
  cases finite_or_infinite P
  · have := Fintype.ofFinite P
    let := Fintype.toLocallyFiniteOrder (α := P)
    rw [eval_stanleyZeta_eq_sum_sum, ← sum_sum_numMultichains]
    simp [eval_natCast_zetaPoly_eq_numMultichains]
  · -- Both sides are `0`: there are infinitely many constant multichains.
    have : Infinite {t : Fin (m + 1) → P // Monotone t} :=
      .of_injective (fun x => ⟨fun _ => x, monotone_const⟩) fun x y h =>
        congrFun (congrArg Subtype.val h) 0
    simp

variable {P} in
/-- If `p` is a polynomial whose value at every large `m : ℕ` is the number of multichains
`t₁ ≤ ⋯ ≤ t_m` of `P`, then `Z(P, x) = p(x - 1)`. -/
theorem stanleyZeta_eq_comp_X_sub_one {p : ℚ[X]}
    (hp : ∀ᶠ m : ℕ in Filter.atTop, p.eval (m : ℚ) = Nat.card {t : Fin m → P // Monotone t}) :
    stanleyZeta P = p.comp (X - 1) := by
  refine eq_of_eventually_eval_natCast_eq ?_
  filter_upwards [(Filter.tendsto_sub_atTop_nat 1).eventually hp, Filter.eventually_ge_atTop 2]
    with n hn h2
  rw [eval_natCast_stanleyZeta P h2, ← hn, eval_comp, eval_sub, eval_X, eval_one,
    Nat.cast_pred (by omega)]

/-- The iterated forward differences of Stanley's zeta polynomial at `2` count chains:
`(Δ^i Z(P, ·))(2) = b_{i+2}` is the number of chains of `P` with `i + 1` elements. -/
theorem fwdDiff_iter_eval_stanleyZeta [Finite P] (i : ℕ) :
    (fwdDiff 1)^[i] (stanleyZeta P).eval 2 = chainCount P (i + 1) := by
  -- The difference at `2` only sees the values at `2, 3, …`, which are sums of binomials.
  have hval (j : ℕ) : (stanleyZeta P).eval (2 + (j : ℚ)) =
      (∑ k ∈ range (Nat.card P), (chainCount P (k + 1) : ℚ) • fun j : ℕ => (j.choose k : ℚ)) j := by
    simp [eval_stanleyZeta, Ring.choose_natCast, mul_comm]
  have h : (fwdDiff 1)^[i] (stanleyZeta P).eval 2 = (fwdDiff 1)^[i]
      (∑ k ∈ range (Nat.card P), (chainCount P (k + 1) : ℚ) • fun j : ℕ => (j.choose k : ℚ)) 0 := by
    simp_rw [fwdDiff_iter_eq_sum_shift, zero_add, nsmul_one, Nat.cast_id, hval]
  rw [h, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp_rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left_iff, mem_range, not_lt]
  exact fun hi => by rw [chainCount_eq_zero_of_card_lt P (by omega), Nat.cast_zero]

/-- `Z(P, 2)` is the number of elements of `P`, with the convention that both are `0` for
infinite `P`. -/
@[simp]
theorem eval_two_stanleyZeta : (stanleyZeta P).eval 2 = Nat.card P := by
  cases finite_or_infinite P
  · simpa using fwdDiff_iter_eval_stanleyZeta P 0
  · simp

/-- `Z(P, 1) = 1 + μ(⊥, ⊤)`, where `μ` is the Möbius function of `P` with a new least element `⊥`
and a new greatest element `⊤` adjoined. -/
theorem eval_one_stanleyZeta [LocallyFiniteOrder (WithBot (WithTop P))]
    [DecidableEq (WithBot (WithTop P))] :
    (stanleyZeta P).eval 1 = 1 + mu ℚ (⊥ : WithBot (WithTop P)) ⊤ := by
  classical
  have : Finite (WithBot (WithTop P)) := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : Finite P := .of_injective _ WithBotTop.coe_injective
  have := Fintype.ofFinite P
  let := Fintype.toLocallyFiniteOrder (α := P)
  have h (a b : P) : (zetaPoly a b).eval (1 - 2) = mu ℚ a b := by
    simpa [show (1 - 2 : ℚ) = -1 by norm_num] using eval_neg_natCast_zetaPoly 1 a b
  simp_rw [eval_stanleyZeta_eq_sum_sum, h, mu_withBot_withTop_eq_sum_sum_sub_one,
    add_sub_cancel]

/-- Stanley's zeta polynomial of a finite poset vanishes exactly when the poset is empty. -/
@[simp]
theorem stanleyZeta_eq_zero_iff [Finite P] : stanleyZeta P = 0 ↔ IsEmpty P := by
  refine ⟨fun h => ?_, fun _ => stanleyZeta_of_isEmpty P⟩
  have h2 := eval_two_stanleyZeta P
  rw [h, eval_zero, eq_comm, Nat.cast_eq_zero, Nat.card_eq_zero] at h2
  exact h2.resolve_right (not_infinite_iff_finite.2 ‹_›)

/-- The leading coefficient of `Z(P, x)` is `b_{d+2} / d!`, where `d` is the degree and `b_{d+2}`
is the number of chains of `P` with `d + 1` elements. For finite nonempty `P`, these are the chains
of maximal length (`TauCeti.natDegree_stanleyZeta`). For infinite `P` both sides are `0` by
convention. -/
theorem leadingCoeff_stanleyZeta :
    (stanleyZeta P).leadingCoeff =
      chainCount P ((stanleyZeta P).natDegree + 1) / (stanleyZeta P).natDegree.factorial := by
  cases finite_or_infinite P
  · rw [← fwdDiff_iter_eval_stanleyZeta, fwdDiff_iter_degree_eq_factorial]
    simp [Nat.factorial_ne_zero]
  · simp

/-- For finite nonempty `P`, the degree of `Z(P, x)` is the length `Order.krullDim P` of the longest
chain of `P`. -/
theorem natDegree_stanleyZeta [Finite P] [Nonempty P] :
    ((stanleyZeta P).natDegree : WithBot ℕ∞) = Order.krullDim P := by
  have hZ : stanleyZeta P ≠ 0 := by simp
  refine le_antisymm ((chainCount_succ_ne_zero_iff P).1 fun h => hZ ?_) ?_
  · rw [← leadingCoeff_eq_zero, leadingCoeff_stanleyZeta, h, Nat.cast_zero, zero_div]
  · rw [Order.krullDim, iSup_le_iff]
    intro l
    by_contra! hl
    refine (chainCount_succ_ne_zero_iff P).2 (Order.le_krullDim_iff.2 ⟨l, rfl⟩) ?_
    rw [← Nat.cast_inj (R := ℚ), ← fwdDiff_iter_eval_stanleyZeta,
      fwdDiff_iter_eq_zero_of_degree_lt (by exact_mod_cast hl)]
    simp

/-- The degree of `Z(P, x)` is the length `Order.krullDim P` of the longest chain of `P`; both
are `⊥` when `P` is empty. -/
theorem degree_stanleyZeta [Finite P] :
    (stanleyZeta P).degree.map (fun n : ℕ => (n : ℕ∞)) = Order.krullDim P := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [stanleyZeta_of_isEmpty, degree_zero, WithBot.map_bot, Order.krullDim_eq_bot]
  · rw [degree_eq_natDegree (by simp), WithBot.map_natCast, ← natDegree_stanleyZeta]
    norm_cast

section BoundedOrder

variable [BoundedOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- For a bounded finite poset, Stanley's zeta polynomial is the zeta polynomial of the pair
`⊥, ⊤`. -/
theorem stanleyZeta_eq_zetaPoly : stanleyZeta P = zetaPoly (⊥ : P) ⊤ := by
  classical
  have : Finite P := Finite.of_locallyFiniteOrder_of_boundedOrder
  have := Fintype.ofFinite P
  refine eq_of_eventually_eval_natCast_eq (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum (b : P) : ∑ a ∈ Iic b, (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b =
      ∑ a, (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b :=
    sum_subset (subset_univ _) fun a _ ha => apply_eq_zero_of_not_le (by simpa using ha) _
  -- `ζ^(m+2)(⊥, ⊤) = ∑_{a ≤ b} ζ(⊥, a) ζ^m(a, b) ζ(b, ⊤)`, and the outer factors are `1`.
  rw [eval_stanleyZeta_eq_sum_sum, eval_natCast_zetaPoly, pow_succ, pow_succ', sum_comm]
  simp [IncidenceAlgebra.mul_apply, eval_natCast_zetaPoly, hsum]

/-- For a bounded finite poset, `Z(P, n) = ζ^n(⊥, ⊤)` for every integer `n`. Here `u` is the zeta
function as a unit of the incidence algebra; its inverse is the Möbius function. -/
theorem eval_intCast_stanleyZeta [DecidableLE P] {u : (IncidenceAlgebra ℚ P)ˣ}
    (hu : (u : IncidenceAlgebra ℚ P) = zeta ℚ) (n : ℤ) :
    (stanleyZeta P).eval (n : ℚ) = (u ^ n).val ⊥ ⊤ := by
  rw [stanleyZeta_eq_zetaPoly, eval_intCast_zetaPoly hu]

/-- For a bounded finite poset, `Z(P, -1) = μ(⊥, ⊤)`. -/
@[simp]
theorem eval_neg_one_stanleyZeta :
    (stanleyZeta P).eval (-1) = mu ℚ (⊥ : P) ⊤ := by
  simpa [stanleyZeta_eq_zetaPoly] using eval_neg_natCast_zetaPoly 1 (⊥ : P) ⊤

omit [LocallyFiniteOrder P] [DecidableEq P] in
/-- For a bounded finite poset, `Z(P, 1) = 1`. -/
@[simp]
theorem eval_one_stanleyZeta_of_boundedOrder [Finite P] : (stanleyZeta P).eval 1 = 1 := by
  classical
  have := Fintype.ofFinite P
  let := Fintype.toLocallyFiniteOrder (α := P)
  simpa [stanleyZeta_eq_zetaPoly] using eval_natCast_zetaPoly 1 (⊥ : P) ⊤

omit [LocallyFiniteOrder P] [DecidableEq P] in
/-- For a bounded poset with `⊥ ≠ ⊤`, `Z(P, 0) = 0`. For infinite `P` this holds because `Z(P, x)`
is `0` by convention. -/
@[simp]
theorem eval_zero_stanleyZeta [Nontrivial P] : (stanleyZeta P).eval 0 = 0 := by
  classical
  cases finite_or_infinite P
  · have := Fintype.ofFinite P
    let := Fintype.toLocallyFiniteOrder (α := P)
    simpa [stanleyZeta_eq_zetaPoly] using eval_natCast_zetaPoly 0 (⊥ : P) ⊤
  · simp

end BoundedOrder

/-- Stanley's zeta polynomial of the lattice of subsets of a type with `n` elements is `X ^ n`. -/
@[simp]
theorem stanleyZeta_finset (α : Type*) [Fintype α] :
    stanleyZeta (Finset α) = X ^ Fintype.card α := by
  classical
  simp [stanleyZeta_eq_zetaPoly, zetaPoly_eq_X_pow_card_sdiff]

end StanleyZeta

end TauCeti
