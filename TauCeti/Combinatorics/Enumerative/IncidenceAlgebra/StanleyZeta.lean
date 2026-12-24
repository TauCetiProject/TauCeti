/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Order.KrullDimension
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.OpenInterval
import TauCeti.Order.Chain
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

* `TauCeti.chainCount P j`: the number of chains of `P` with `j` elements.
* `TauCeti.stanleyZeta P`: Stanley's zeta polynomial of `P`.

## Main results

* `TauCeti.chainCount_succ_ne_zero_iff`: a finite `P` has a chain with `k + 1` elements exactly when
  `k ≤ Order.krullDim P`.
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

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.12, (3.51) and
  Proposition 3.12.1.
* The definition, the main statements, and the proofs of the forward-difference formula and of the
  comparison with `Z(⊥, ⊤; x)` are adapted from
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `zetaPolynomial` in
  `EnumerativeCombinatorics/Definitions.lean`, and `eval_zetaPolynomial`,
  `fwdDiff_iter_eval_zetaPolynomial`, `chainCount_hat_ne_zero_iff`, `natDegree_zetaPolynomial`,
  `leadingCoeff_zetaPolynomial`, `eval_two_zetaPolynomial`, `eval_one_zetaPolynomial`,
  `eval_zetaPolynomial_eq_zetaUnit_zpow`, `eval_neg_one_zetaPolynomial`,
  `eval_zero_zetaPolynomial` and `eval_one_zetaPolynomial_of_boundedOrder` in
  `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean`. As in its
  `card_filter_eq_sum_natCard`, multichains and chains are counted by their two ends.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

section ChainCount

variable (P : Type*) [PartialOrder P]

/-- The number of chains of `P` with `j` elements, counted as finite sets. Being a `Nat.card`, it
is `0` when there are infinitely many. -/
noncomputable def chainCount (j : ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ #C = j}

/-- `chainCount P j` is the `Nat.card` of the type of chains of `P` with `j` elements. -/
theorem chainCount_def (j : ℕ) :
    chainCount P j = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ #C = j} := (rfl)

/-- The empty set is the only chain without elements. -/
@[simp]
theorem chainCount_zero : chainCount P 0 = 1 := by
  rw [chainCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨∅, by simp⟩, fun C => Subtype.ext (card_eq_zero.1 C.property.2)⟩

/-- The chains with one element are the elements of `P`. -/
@[simp]
theorem chainCount_one : chainCount P 1 = Nat.card P := by
  rw [chainCount_def]
  refine (Nat.card_eq_of_bijective (fun x : P => ⟨{x}, by simp⟩) ⟨fun x y h => ?_,
    fun C => ?_⟩).symm
  · simpa using h
  · obtain ⟨x, hx⟩ := card_eq_one.1 C.property.2
    exact ⟨x, Subtype.ext hx.symm⟩

/-- A finite poset has no chain with more elements than the poset. -/
theorem chainCount_eq_zero_of_card_lt [Finite P] {j : ℕ} (hj : Nat.card P < j) :
    chainCount P j = 0 := by
  have := Fintype.ofFinite P
  rw [chainCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun C => ?_⟩
  have := C.property.2 ▸ card_le_univ C.val
  rw [Nat.card_eq_fintype_card] at hj
  omega

variable {P} in
/-- Isomorphic posets have the same numbers of chains. -/
theorem _root_.OrderIso.chainCount_eq {Q : Type*} [PartialOrder Q] (e : P ≃o Q) (j : ℕ) :
    chainCount P j = chainCount Q j := by
  rw [chainCount_def, chainCount_def]
  refine Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun C => ?_)
  simp [IsChain, Set.Pairwise]

/-- The chains with `k + 1` elements, counted by their least and greatest elements: they are the
chains of length `k` between two elements of the poset. -/
theorem sum_sum_numChains [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] (k : ℕ) :
    ∑ a : P, ∑ b : P, numChains k a b = chainCount P (k + 1) := by
  classical
  have hmem {a b : P} {C : Finset P} : C ∈ chainsBetween a b ↔
      IsChain (· ≤ ·) (C : Set P) ∧ IsLeast (C : Set P) a ∧ IsGreatest (C : Set P) b := by
    simp only [mem_chainsBetween, IsLeast, IsGreatest, mem_lowerBounds, mem_upperBounds, mem_coe,
      subset_iff, mem_Icc]
    grind
  let IsEnds (x : P × P) (C : Finset P) : Prop :=
    IsLeast (C : Set P) x.1 ∧ IsGreatest (C : Set P) x.2
  let chains : Finset (Finset P) := {C | IsChain (· ≤ ·) (C : Set P) ∧ #C = k + 1}
  calc ∑ a : P, ∑ b : P, numChains k a b
      = ∑ x : P × P, #{C ∈ chains | IsEnds x C} := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [numChains_def]
        congr 1
        ext C
        simp only [chains, IsEnds, mem_filter, hmem, mem_univ, true_and]
        tauto
    _ = ∑ C ∈ chains, #{x : P × P | IsEnds x C} :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm
    _ = #chains := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun C hC => ?_
        obtain ⟨hchain, hcard⟩ := (mem_filter.1 hC).2
        have hne : (C : Set P).Nonempty := coe_nonempty.2 (card_pos.1 (by omega))
        obtain ⟨a, ha⟩ := hchain.exists_isLeast C.finite_toSet hne
        obtain ⟨b, hb⟩ := hchain.exists_isGreatest C.finite_toSet hne
        refine card_eq_one.2 ⟨(a, b), ?_⟩
        ext x
        simp only [IsEnds, mem_filter, mem_univ, true_and, mem_singleton, Prod.ext_iff]
        exact ⟨fun h => ⟨h.1.unique ha, h.2.unique hb⟩, fun h => ⟨h.1 ▸ ha, h.2 ▸ hb⟩⟩
    _ = chainCount P (k + 1) := by
        rw [chainCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A finite poset has a chain with `k + 1` elements exactly when its length, the length
`Order.krullDim P` of its longest chain, is at least `k`. -/
theorem chainCount_succ_ne_zero_iff [Finite P] {k : ℕ} :
    chainCount P (k + 1) ≠ 0 ↔ (k : WithBot ℕ∞) ≤ Order.krullDim P := by
  classical
  have := Fintype.ofFinite P
  constructor
  · intro h
    rw [chainCount_def, Nat.card_ne_zero] at h
    obtain ⟨⟨C, hC, hcard⟩⟩ := h.1
    -- The linear order on the chain extends the order induced from `P`.
    let := hC.lt_of_le.linearOrder
    have hk : Order.krullDim (C : Set P) = k :=
      Order.krullDim_eq_natCast_iff_natCard_eq.2 (by simp [hcard])
    exact hk ▸ Order.krullDim_le_of_strictMono _ (Subtype.val_strictMono _)
  · intro h
    obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.1 h
    rw [chainCount_def, Nat.card_ne_zero]
    refine ⟨⟨univ.map ⟨l, l.strictMono.injective⟩, ?_, by simp⟩, inferInstance⟩
    simpa using l.strictMono.monotone.isChain_range

end ChainCount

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
    rw [zetaPoly_eq_sum_range ((card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm),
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
    simp [stanleyZeta]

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
  · simp [stanleyZeta]

/-- `Z(P, 1) = 1 + μ(⊥, ⊤)`, where `μ` is the Möbius function of `P` with a new least element `⊥`
and a new greatest element `⊤` adjoined. -/
theorem eval_one_stanleyZeta [LocallyFiniteOrder (WithBot (WithTop P))]
    [DecidableEq (WithBot (WithTop P))] :
    (stanleyZeta P).eval 1 = 1 + mu ℚ (⊥ : WithBot (WithTop P)) ⊤ := by
  classical
  have : Finite (WithBot (WithTop P)) := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : Finite P := .of_injective _ (WithBot.coe_injective.comp WithTop.coe_injective)
  have := Fintype.ofFinite P
  let := Fintype.toLocallyFiniteOrder (α := P)
  have h (a b : P) : (zetaPoly a b).eval (1 - 2) = mu ℚ a b := by
    simpa [show (1 - 2 : ℚ) = -1 by norm_num] using eval_neg_natCast_zetaPoly 1 a b
  simp_rw [eval_stanleyZeta_eq_sum_sum, h, mu_withBot_withTop_eq_sum_sum_sub_one,
    add_sub_cancel]

/-- Stanley's zeta polynomial of a finite poset vanishes exactly when the poset is empty. -/
@[simp]
theorem stanleyZeta_eq_zero_iff [Finite P] : stanleyZeta P = 0 ↔ IsEmpty P := by
  refine ⟨fun h => ?_, fun h => by simp [stanleyZeta]⟩
  have h2 := eval_two_stanleyZeta P
  rw [h, eval_zero, eq_comm, Nat.cast_eq_zero, Nat.card_eq_zero] at h2
  exact h2.resolve_right (not_infinite_iff_finite.2 ‹_›)

/-- The leading coefficient of `Z(P, x)` is `b_{d+2} / d!`, where `d` is the degree and `b_{d+2}`
is the number of chains of `P` with `d + 1` elements. For nonempty `P`, these are the chains of
maximal length (`TauCeti.natDegree_stanleyZeta`). -/
theorem leadingCoeff_stanleyZeta [Finite P] :
    (stanleyZeta P).leadingCoeff =
      chainCount P ((stanleyZeta P).natDegree + 1) / (stanleyZeta P).natDegree.factorial := by
  rw [← fwdDiff_iter_eval_stanleyZeta, fwdDiff_iter_degree_eq_factorial]
  simp [Nat.factorial_ne_zero]

/-- For nonempty `P`, the degree of `Z(P, x)` is the length `Order.krullDim P` of the longest chain
of `P`. -/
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
  · rw [(stanleyZeta_eq_zero_iff P).2 hP, degree_zero, WithBot.map_bot, Order.krullDim_eq_bot]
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
  · simp [stanleyZeta]

end BoundedOrder

end StanleyZeta

end TauCeti
