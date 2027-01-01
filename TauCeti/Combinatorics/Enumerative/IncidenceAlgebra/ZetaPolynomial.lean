/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
public import TauCeti.Order.Chain
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricInverse
import Mathlib.Order.Fin.Tuple
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Order.Fin.Tuple

/-!
# Chain counts and the zeta polynomial of a pair of elements

Let `a, b` be elements of a locally finite partial order. A *chain of length `k`* from `a` to
`b` is a chain `a = t₀ < t₁ < ⋯ < t_k = b`, counted as its set of elements, and
`TauCeti.numChains k a b` is the number `c_k(a, b)` of them. An *`m`-step multichain* from `a`
to `b` is a monotone map `t : Fin (m + 1) → P` with `t 0 = a` and `t m = b`, and
`TauCeti.numMultichains m a b` is their number (multichains make sense in any locally finite
preorder).

The **zeta polynomial** of the pair `a, b` is
`Z(a, b; x) = ∑_{k < #[a, b]} c_k(a, b) (x choose k) ∈ ℚ[x]`, where `(x choose k)` is the binomial
polynomial `Ring.choose X k`. For `a = ⊥` and `b = ⊤` in a bounded finite poset this is
Stanley's zeta polynomial `Z(P, x)`. Its values at the integers are the entries of the powers of
the zeta and Möbius functions in the incidence algebra: for every natural `m`,

* `Z(a, b; m) = ζ^m(a, b)`, the number of `m`-step multichains from `a` to `b`
  (`TauCeti.eval_natCast_zetaPoly`, `IncidenceAlgebra.zeta_pow_apply`);
* `Z(a, b; -m) = μ^m(a, b)` (`TauCeti.eval_neg_natCast_zetaPoly`).

For `m = 1` the second identity is Philip Hall's theorem `μ(a, b) = c_0 - c_1 + c_2 - ⋯`.

The proof writes `ζ = 1 + η` with `η = ζ - 1`. Removing the top element of a chain shows that
`η^k(a, b) = c_k(a, b)` (`IncidenceAlgebra.zeta_sub_one_pow_apply`), which vanishes once
`k ≥ #[a, b]`. Hence evaluating a polynomial in `η` at `(a, b)` only sees its coefficients
below `#[a, b]` (`Polynomial.aeval_zeta_sub_one_apply`). The binomial theorem gives
`ζ^m = (1 + η)^m`, and the Chu–Vandermonde identity shows that `(1 + η)^m` times
`∑_k (-m choose k) η^k` is the identity on every interval, so this sum agrees with `μ^m` there.
The coefficients `(-m choose k)` are those of the binomial series
`PowerSeries.binomialSeries ℚ (-m)`, the inverse of `(1 + X)^m`.

## Main definitions

* `TauCeti.numChains k a b`: the number of chains of length `k` from `a` to `b`.
* `TauCeti.numMultichains m a b`: the number of `m`-step multichains from `a` to `b`.
* `TauCeti.zetaPoly a b`: the zeta polynomial of the pair `a, b`.

## Main results

* `IncidenceAlgebra.zeta_sub_one_pow_apply`: `(ζ - 1)^k(a, b) = c_k(a, b)`. It vanishes when `k`
  exceeds the length of `[a, b]`, that is, its Krull dimension
  (`IncidenceAlgebra.zeta_sub_one_pow_apply_eq_zero`).
* `IncidenceAlgebra.isUnit_two_sub_zeta`, `IncidenceAlgebra.inverse_two_sub_zeta_apply`: over any
  ring `2 - ζ` is a unit, and `(2 - ζ)⁻¹(a, b)` is the number of all chains from `a` to `b`.
* `IncidenceAlgebra.zeta_pow_apply`: `ζ^m(a, b)` is the number of `m`-step multichains,
  `IncidenceAlgebra.numMultichains_one_of_le` is its case `m = 1`, and
  `IncidenceAlgebra.zeta_sq_apply` is its case `m = 2`: `ζ²(a, b) = #[a, b]`.
* `TauCeti.sum_sum_numChains`: in a finite partial order, the numbers of chains of length `k` from
  `a` to `b` add up to the number `TauCeti.chainCount P (k + 1)` of chains with `k + 1` elements.
* `TauCeti.sum_sum_numMultichains`: in a finite preorder, the numbers of `m`-step multichains from
  `a` to `b` add up to the number of monotone maps `Fin (m + 1) → P`.
* `OrderEmbedding.numMultichains_map`: multichain counts are invariant under order embeddings with
  order-connected range.
* `TauCeti.natCard_monotone_fin_eq_sum_numMultichains`: in a finite order with `⊥`, the number of
  monotone maps `Fin m → P` is `∑ x, numMultichains m ⊥ x`.
* `TauCeti.eval_natCast_zetaPoly`: `Z(a, b; m) = ζ^m(a, b)`, and
  `TauCeti.eval_natCast_zetaPoly_eq_numMultichains`: `Z(a, b; m)` counts `m`-step multichains.
* `TauCeti.fwdDiff_iter_eval_zetaPoly`: the `k`-th forward difference of `Z(a, b; x)` at `x = 0` is
  `c_k(a, b)`.
* `TauCeti.numChains_eq_factorial_mul_stirlingSecond_of_zetaPoly_eq_X_pow`: if `Z(a, b; x) = x ^ n`,
  then `c_k(a, b) = k! S(n, k)`.
* `TauCeti.eval_neg_natCast_zetaPoly`: `Z(a, b; -m) = μ^m(a, b)`.
* `TauCeti.zetaPoly_comp_X_add_one`: `Z(a, b; x + 1) = ∑_{a ≤ t ≤ b} Z(a, t; x)`.
* `TauCeti.eval_intCast_zetaPoly`: `Z(a, b; n) = ζ^n(a, b)` for every integer `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.6, Proposition 3.8.5 and
  §3.12, Proposition 3.12.1.
* Counting multichains and chains by their two ends (`TauCeti.sum_sum_numMultichains`,
  `TauCeti.sum_sum_numChains`) is adapted from `card_filter_eq_sum_natCard`, and the statement of
  `TauCeti.eval_intCast_zetaPoly` from `eval_zetaPolynomial_eq_zetaUnit_zpow`, and
  `TauCeti.fwdDiff_iter_eval_zetaPoly` is the analogue for a pair of elements of
  `fwdDiff_iter_eval_zetaPolynomial`, all in
  `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
* C. Defant, [*EnumerativeCombinatorics*](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` (`numMultichains_congr`,
  `numMultichains_succ_eq_sum_Iic`), for the invariance of multichain counts and the count of
  monotone maps.
-/

public section

open Finset Polynomial IncidenceAlgebra
open scoped Ring

namespace TauCeti

section NumChains

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- The number `c_k(a, b)` of chains `a = t₀ < t₁ < ⋯ < t_k = b` of length `k` from `a` to
`b`: the chains contained in `[a, b]`, containing `a` and `b`, with `k + 1` elements. -/
noncomputable def numChains (k : ℕ) (a b : P) : ℕ :=
  #{C ∈ chainsBetween a b | #C = k + 1}

/-- `numChains k a b` counts the chains from `a` to `b` with `k + 1` elements. -/
theorem numChains_def (k : ℕ) (a b : P) :
    numChains k a b = #{C ∈ chainsBetween a b | #C = k + 1} := (rfl)

/-- `numChains k a b` is the number of chains of `P` with `k + 1` elements that contain `a` and
`b` and lie in `[a, b]`. -/
theorem numChains_eq_natCard (k : ℕ) (a b : P) :
    numChains k a b = Nat.card {C : Finset P //
      IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1} := by
  rw [numChains_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun C => by
    simp only [mem_filter, mem_chainsBetween]
    tauto

/-- There is one chain of length `0` from `a` to `a`, and none from `a` to `b ≠ a`. -/
@[simp]
theorem numChains_zero (a b : P) : numChains 0 a b = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab
    simp [numChains_def, filter_singleton]
  · rw [numChains_def, card_eq_zero, filter_eq_empty_iff]
    intro C hC hcard
    obtain ⟨x, rfl⟩ := card_eq_one.1 hcard
    obtain ⟨-, -, ha, hb⟩ := mem_chainsBetween.1 hC
    exact hab ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm)

/-- *Chain recursion*: removing the top element `b`, a chain of length `k + 1` from `a` to `b`
is a chain of length `k` from `a` to some `x ∈ [a, b)`. -/
theorem numChains_succ (k : ℕ) (a b : P) :
    numChains (k + 1) a b = ∑ x ∈ Ico a b, numChains k a x := by
  by_cases hab : a = b
  · subst hab
    rw [numChains_def, chainsBetween_self, Ico_self, sum_empty]
    simp
  · simp_rw [numChains_def, card_filter, sum_chainsBetween_eq_sum_Ico hab]
    refine sum_congr rfl fun x hx => sum_congr rfl fun D hD => ?_
    rw [card_insert_of_notMem (notMem_of_mem_chainsBetween (mem_Ico.1 hx).2 hD)]
    simp

/-- A chain from `a` to `b` has at most `#[a, b]` elements, so `c_k(a, b) = 0` for
`k ≥ #[a, b]`. -/
theorem numChains_eq_zero_of_card_le {k : ℕ} {a b : P} (hk : #(Icc a b) ≤ k) :
    numChains k a b = 0 := by
  rw [numChains_def, card_eq_zero, filter_eq_empty_iff]
  intro C hC hcard
  have := card_le_card (mem_chainsBetween.1 hC).1
  omega

/-- There are no chains from `a` to `b` unless `a ≤ b`. -/
@[simp]
theorem numChains_eq_zero_of_not_le {k : ℕ} {a b : P} (hab : ¬a ≤ b) : numChains k a b = 0 :=
  numChains_eq_zero_of_card_le (by simp [Icc_eq_empty hab])

/-- The number of all chains from `a` to `b` is the sum over `k < N` of the numbers `c_k(a, b)` of
chains of length `k`, for any `N ≥ #[a, b]`. -/
theorem sum_range_numChains {a b : P} {N : ℕ} (hN : #(Icc a b) ≤ N) :
    ∑ k ∈ range N, numChains k a b = #(chainsBetween a b) := by
  have hpos {C : Finset P} (hC : C ∈ chainsBetween a b) : 0 < #C :=
    card_pos.2 ⟨a, (mem_chainsBetween.1 hC).2.2.1⟩
  rw [card_eq_sum_card_fiberwise (f := fun C => #C - 1) (t := range N) fun C hC => ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [numChains_def]
    exact congrArg card <| filter_congr fun C hC => by have := hpos hC; omega
  · have := hpos hC
    have := card_le_card (mem_chainsBetween.1 hC).1
    simp only [mem_coe, mem_range]
    omega

/-- The chains with `k + 1` elements, counted by their least and greatest elements: they are the
chains of length `k` between two elements of the poset. -/
theorem sum_sum_numChains [Fintype P] (k : ℕ) :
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

end NumChains

section NumMultichains

variable {P : Type*} [Preorder P]

/-- The number of `m`-step multichains `a = t₀ ≤ t₁ ≤ ⋯ ≤ t_m = b` from `a` to `b`, that is, of
monotone maps `t : Fin (m + 1) → P` with `t 0 = a` and `t m = b`. Being a `Nat.card`, it is `0`
when there are infinitely many such maps (for instance for `m = 2`, `a = 0` and `b = 1` in `ℚ`).
In a locally finite order there are only finitely many (`instFiniteMultichains`), so it is
their actual number. -/
noncomputable def numMultichains (m : ℕ) (a b : P) : ℕ :=
  Nat.card {t : Fin (m + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b}

/-- `numMultichains m a b` is the `Nat.card` of the monotone maps `Fin (m + 1) → P` from `a` to
`b`; it is their number when there are finitely many, for instance in a locally finite order,
and `0` otherwise. -/
theorem numMultichains_def (m : ℕ) (a b : P) :
    numMultichains m a b =
      Nat.card {t : Fin (m + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b} := (rfl)

/-- There are finitely many multichains between two elements: all their entries lie in
`[a, b]`. -/
instance instFiniteMultichains [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    Finite {t : Fin (m + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b} := by
  refine Finite.of_injective
    (fun t : {t : Fin (m + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b} =>
      fun i => (⟨t.val i, ?_⟩ : Set.Icc a b)) fun s t hst => Subtype.ext <| funext fun i =>
        congrArg Subtype.val (congrFun hst i)
  obtain ⟨t, hmono, h0, hlast⟩ := t
  exact ⟨h0 ▸ hmono (Fin.zero_le i), hlast ▸ hmono (Fin.le_last i)⟩

/-- There is one `0`-step multichain from `a` to `a`, and none from `a` to `b ≠ a`. -/
@[simp]
theorem numMultichains_zero [DecidableEq P] (a b : P) :
    numMultichains 0 a b = if a = b then 1 else 0 := by
  rw [numMultichains_def]
  split_ifs with hab
  · subst hab
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun s t => Subtype.ext <| funext fun i => ?_⟩, ⟨⟨fun _ => a, monotone_const,
      rfl, rfl⟩⟩⟩
    rw [Subsingleton.elim (α := Fin 1) i 0, s.property.2.1, t.property.2.1]
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun t => hab ?_⟩
    obtain ⟨t, -, h0, hlast⟩ := t
    rw [Fin.last_zero] at hlast
    exact h0.symm.trans hlast

/-- There are no multichains from `a` to `b` unless `a ≤ b`. -/
@[simp]
theorem numMultichains_eq_zero_of_not_le {m : ℕ} {a b : P} (hab : ¬a ≤ b) :
    numMultichains m a b = 0 := by
  rw [numMultichains_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun t => hab ?_⟩
  obtain ⟨t, hmono, h0, hlast⟩ := t
  rw [← h0, ← hlast]
  exact hmono (Fin.zero_le _)

/-- The multichains with `m` steps in a finite preorder, that is, the monotone maps
`Fin (m + 1) → P`, counted by their two ends. -/
theorem sum_sum_numMultichains [Fintype P] (m : ℕ) :
    ∑ a : P, ∑ b : P, numMultichains m a b = Nat.card {t : Fin (m + 1) → P // Monotone t} := by
  let ends (t : {t : Fin (m + 1) → P // Monotone t}) : P × P :=
    (t.val 0, t.val (Fin.last m))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv ends), Nat.card_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [numMultichains_def]
  exact Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter Monotone
    fun t : Fin (m + 1) → P => t 0 = a ∧ t (Fin.last m) = b).symm.trans
      (Equiv.subtypeEquivRight fun t => by simp [ends])

/-- The `(m + 1)`-step multichains from `a` to `b` whose entry after `a` is `x` are the `m`-step
multichains from `x` to `b` with `a` prepended. -/
private def multichainsSuccFiberEquiv [LocallyFiniteOrder P] (m : ℕ) (a b : P) (x : Icc a b) :
    {t : {t : Fin (m + 2) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last (m + 1)) = b} //
      t.val 1 = x} ≃ {t : Fin (m + 1) → P // Monotone t ∧ t 0 = x ∧ t (Fin.last m) = b} where
  toFun t := ⟨Fin.tail t.val.val, t.val.property.1.comp Fin.strictMono_succ.monotone,
    by simp only [Fin.tail_def, Fin.succ_zero_eq_one]; exact t.property,
    by simp only [Fin.tail_def, Fin.succ_last]; exact t.val.property.2.2⟩
  invFun t := ⟨⟨Fin.cons a t.val, monotone_vecCons.2
    ⟨(mem_Icc.1 x.property).1.trans_eq t.property.2.1.symm, t.property.1⟩, by rw [Fin.cons_zero],
      by rw [Fin.cons_last]; exact t.property.2.2⟩,
    by simp only [Fin.cons_one]; exact t.property.2.1⟩
  left_inv t := Subtype.ext <| Subtype.ext <|
    (congrArg (fun c => Fin.cons c (Fin.tail t.val.val)) t.val.property.2.1.symm).trans
      (Fin.cons_self_tail t.val.val)
  right_inv t := Subtype.ext <| Fin.tail_cons (α := fun _ => P) a t.val

/-- *Multichain recursion*: an `(m + 1)`-step multichain from `a` to `b` is a first step
`a ≤ x` with `x ∈ [a, b]` followed by an `m`-step multichain from `x` to `b`. -/
theorem numMultichains_succ [LocallyFiniteOrder P] (m : ℕ) (a b : P) :
    numMultichains (m + 1) a b = ∑ x ∈ Icc a b, numMultichains m x b := by
  let f : {t : Fin (m + 2) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last (m + 1)) = b} → Icc a b :=
    fun t => ⟨t.val 1, mem_Icc.2
      ⟨t.property.2.1.symm.trans_le (t.property.1 (Fin.zero_le 1)),
        (t.property.1 (Fin.le_last 1)).trans_eq t.property.2.2⟩⟩
  rw [numMultichains_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    ← sum_coe_sort (Icc a b)]
  exact sum_congr rfl fun x _ => Nat.card_congr <|
    (Equiv.subtypeEquivRight fun t => by simp [f, Subtype.ext_iff]).trans
      (multichainsSuccFiberEquiv m a b x)

/-- The multichain counts are invariant under order embeddings with order-connected range: such an
embedding identifies the multichains from `a` to `b` with those from `f a` to `f b`. -/
theorem _root_.OrderEmbedding.numMultichains_map {Q : Type*} [Preorder Q] (f : P ↪o Q)
    (hf : (Set.range f).OrdConnected) (m : ℕ) (a b : P) :
    numMultichains m (f a) (f b) = numMultichains m a b := by
  rw [numMultichains_def, numMultichains_def]
  refine (Nat.card_congr <| Equiv.ofBijective (fun t => ⟨f ∘ t.val, f.monotone.comp t.property.1,
    congrArg f t.property.2.1, congrArg f t.property.2.2⟩) ⟨fun s t hst => Subtype.ext <|
      f.injective.comp_left (congrArg Subtype.val hst), ?_⟩).symm
  rintro ⟨u, hu, h0, hm⟩
  have hmem (i : Fin (m + 1)) : u i ∈ Set.range f :=
    hf.out (Set.mem_range_self a) (Set.mem_range_self b)
      ⟨h0 ▸ hu (Fin.zero_le i), hm ▸ hu (Fin.le_last i)⟩
  obtain ⟨t, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 (Set.range_subset_iff.2 hmem)
  exact ⟨⟨t, fun i j hij => f.le_iff_le.1 (hu hij), f.injective h0, f.injective hm⟩, rfl⟩

/-- In a finite order with a least element, every monotone map `Fin m → P` is an `m`-step multichain
from `⊥` to some `x` with its first entry `⊥` removed, so the number of these maps is the sum of the
multichain counts from `⊥`. -/
theorem natCard_monotone_fin_eq_sum_numMultichains [OrderBot P] [Fintype P] (m : ℕ) :
    Nat.card {f : Fin m → P // Monotone f} = ∑ x : P, numMultichains m ⊥ x := by
  simp_rw [numMultichains_def]
  rw [← Nat.card_sigma]
  exact Nat.card_congr (monotoneFinEquivSigma m)

end NumMultichains

section ZetaPoly

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- The **zeta polynomial** of the pair `a, b`:
`Z(a, b; x) = ∑_{k < #[a, b]} c_k(a, b) (x choose k)`, where `c_k(a, b) = numChains k a b` is
the number of chains of length `k` from `a` to `b` and `(x choose k)` is the binomial polynomial
`x (x - 1) ⋯ (x - k + 1) / k!`. For `a = ⊥` and `b = ⊤` in a bounded finite poset it is the
zeta polynomial of the poset. -/
noncomputable def zetaPoly (a b : P) : ℚ[X] :=
  ∑ k ∈ range #(Icc a b), (numChains k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k

/-- The zeta polynomial as a sum over `k < N` for any `N ≥ #[a, b]`; for instance `N` may be the
cardinality of a finite poset. -/
theorem zetaPoly_eq_sum_range {a b : P} {N : ℕ} (hN : #(Icc a b) ≤ N) :
    zetaPoly a b = ∑ k ∈ range N, (numChains k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k := by
  rw [zetaPoly]
  refine sum_subset (range_mono hN) fun k _ hk => ?_
  rw [numChains_eq_zero_of_card_le (by simpa using hk), Nat.cast_zero, zero_mul]

/-- The value of the zeta polynomial at `r` is `∑_{k < N} c_k(a, b) (r choose k)` for any
`N ≥ #[a, b]`. -/
theorem eval_zetaPoly_eq_sum_range (r : ℚ) {a b : P} {N : ℕ} (hN : #(Icc a b) ≤ N) :
    (zetaPoly a b).eval r = ∑ k ∈ range N, Ring.choose r k * numChains k a b := by
  rw [zetaPoly_eq_sum_range hN, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_natCast, ← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, eval_X,
    mul_comm]

/-- The value of the zeta polynomial at `r` is `∑_k c_k(a, b) (r choose k)`. -/
theorem eval_zetaPoly (r : ℚ) (a b : P) :
    (zetaPoly a b).eval r = ∑ k ∈ range #(Icc a b), Ring.choose r k * numChains k a b :=
  eval_zetaPoly_eq_sum_range r le_rfl

/-- The zeta polynomial vanishes unless `a ≤ b`. -/
@[simp]
theorem zetaPoly_of_not_le {a b : P} (hab : ¬a ≤ b) : zetaPoly a b = 0 := by
  simp [zetaPoly, Icc_eq_empty hab]

/-- The zeta polynomial of a one-element interval is `1`. -/
@[simp]
theorem zetaPoly_self (a : P) : zetaPoly a a = 1 := by
  simp [zetaPoly, numChains_zero]

end ZetaPoly

end TauCeti

namespace IncidenceAlgebra

open TauCeti

variable {R P : Type*}

/-- The incidence function `ζ - 1` has zero diagonal. -/
@[simp]
theorem zeta_sub_one_apply_self [AddGroup R] [One R] [Preorder P] [DecidableEq P] [DecidableLE P]
    (a : P) : (zeta R - 1 : IncidenceAlgebra R P) a a = 0 := by
  simp [sub_apply]

section PartialOrder

variable [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- The powers of `η = ζ - 1` count chains: `(ζ - 1)^k(a, b)` is the number of chains of length
`k` from `a` to `b`. -/
theorem zeta_sub_one_pow_apply [Ring R] (k : ℕ) (a b : P) :
    ((zeta R - 1 : IncidenceAlgebra R P) ^ k) a b = numChains k a b := by
  induction k generalizing b with
  | zero => rw [pow_zero, one_apply, numChains_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, mul_apply, numChains_succ, Nat.cast_sum]
    by_cases hab : a ≤ b
    · rw [Icc_eq_cons_Ico hab, sum_cons, zeta_sub_one_apply_self, mul_zero, zero_add]
      refine sum_congr rfl fun x hx => ?_
      have hxb := (mem_Ico.1 hx).2
      rw [sub_apply, zeta_of_le hxb.le, one_apply, ite_eq_right hxb.ne, sub_zero, mul_one, ih]
    · simp [Icc_eq_empty hab, Ico_eq_empty (mt le_of_lt hab)]

/-- `(ζ - 1)^k(a, b) = 0` when `k` exceeds the length of the interval `[a, b]`, that is, its Krull
dimension. -/
theorem zeta_sub_one_pow_apply_eq_zero [Ring R] {k : ℕ} {a b : P}
    (h : Order.krullDim (Set.Icc a b) < k) : ((zeta R - 1 : IncidenceAlgebra R P) ^ k) a b = 0 :=
  pow_apply_eq_zero_of_krullDim_lt _ zeta_sub_one_apply_self h

/-- On a finite partial order with at most `k` elements, `(ζ - 1)^k = 0`. -/
theorem zeta_sub_one_pow_eq_zero_of_card_le [Ring R] [Fintype P] {k : ℕ}
    (h : Fintype.card P ≤ k) : (zeta R - 1 : IncidenceAlgebra R P) ^ k = 0 :=
  pow_eq_zero_of_card_le _ zeta_sub_one_apply_self h

private theorem two_sub_zeta [Ring R] :
    (2 - zeta R : IncidenceAlgebra R P) = 1 - (zeta R - 1) := by
  rw [sub_sub_eq_add_sub, one_add_one_eq_two]

/-- Over a ring, `2 - ζ` is a unit of the incidence algebra. -/
theorem isUnit_two_sub_zeta [Ring R] : IsUnit (2 - zeta R : IncidenceAlgebra R P) := by
  rw [two_sub_zeta]
  exact isUnit_one_sub _ zeta_sub_one_apply_self

/-- The inverse of `2 - ζ` counts all chains: `(2 - ζ)⁻¹(a, b)` is the number of chains from `a` to
`b`, which is the sum over `k` of the numbers `c_k(a, b)` by `TauCeti.sum_range_numChains`. -/
theorem inverse_two_sub_zeta_apply [Ring R] (a b : P) :
    (2 - zeta R : IncidenceAlgebra R P)⁻¹ʳ a b = #(chainsBetween a b) := by
  rw [two_sub_zeta, inverse_one_sub_apply _ zeta_sub_one_apply_self le_rfl,
    ← sum_range_numChains le_rfl, Nat.cast_sum]
  exact sum_congr rfl fun k _ => zeta_sub_one_pow_apply k a b

end PartialOrder

section Preorder

variable [Preorder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- The powers of the zeta function count multichains: `ζ^m(a, b)` is the number of `m`-step
multichains `a = t₀ ≤ t₁ ≤ ⋯ ≤ t_m = b`. -/
theorem zeta_pow_apply [Semiring R] (m : ℕ) (a b : P) :
    (zeta R ^ m : IncidenceAlgebra R P) a b = numMultichains m a b := by
  induction m generalizing a with
  | zero => rw [pow_zero, one_apply, numMultichains_zero]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', mul_apply, numMultichains_succ, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [zeta_of_le (mem_Icc.1 hx).1, one_mul, ih]

omit [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] in
/-- For `a ≤ b`, there is a unique `1`-step multichain from `a` to `b`. -/
theorem numMultichains_one_of_le {a b : P} (hab : a ≤ b) : numMultichains 1 a b = 1 := by
  rw [numMultichains_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun s t => Subtype.ext <| funext fun i => ?_⟩,
    ⟨⟨fun i => if i = 0 then a else b, ?_, ?_, ?_⟩⟩⟩
  · fin_cases i
    · exact s.property.2.1.trans t.property.2.1.symm
    · simpa using s.property.2.2.trans t.property.2.2.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp
  · simp

/-- The square of the zeta function counts the elements of an interval: `ζ²(a, b) = #[a, b]`. -/
@[simp]
theorem zeta_sq_apply [Semiring R] (a b : P) :
    (zeta R ^ 2 : IncidenceAlgebra R P) a b = #(Icc a b) := by
  classical
  rw [zeta_pow_apply, numMultichains_succ, Nat.cast_sum]
  have h1 (x : P) (hx : x ∈ Icc a b) : (numMultichains 1 x b : R) = 1 := by
    rw [numMultichains_one_of_le (mem_Icc.1 hx).2, Nat.cast_one]
  rw [Finset.sum_congr rfl fun x hx => h1 x hx]
  simp

end Preorder

end IncidenceAlgebra

namespace Polynomial

open TauCeti

variable {R P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- Evaluating a polynomial `p` in `η = ζ - 1` at `(a, b)` only sees the coefficients of `p` of
degree below `N` for any `N ≥ #[a, b]`: `p(η)(a, b) = ∑_{k < N} p_k c_k(a, b)`. -/
theorem aeval_zeta_sub_one_apply [CommRing R] (p : R[X]) {a b : P} {N : ℕ}
    (hN : #(Icc a b) ≤ N) :
    (aeval (zeta R - 1 : IncidenceAlgebra R P) p) a b =
      ∑ k ∈ range N, p.coeff k * numChains k a b := by
  rw [aeval_eq_sum_range' (lt_max_of_lt_left (Nat.lt_succ_self p.natDegree) : _ < max _ N),
    _root_.sum_apply]
  simp only [IncidenceAlgebra.coe_constSMul, Pi.smul_apply, Finset.sum_apply,
    zeta_sub_one_pow_apply, smul_eq_mul]
  exact (sum_subset (range_mono (le_max_right _ _)) fun k _ hk => by
    rw [numChains_eq_zero_of_card_le (hN.trans (by simpa using hk)), Nat.cast_zero,
      mul_zero]).symm

end Polynomial

namespace TauCeti

open IncidenceAlgebra

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- `ζ^m = (1 + η)^m` with `η = ζ - 1`. -/
private theorem zeta_pow_eq_aeval (m : ℕ) :
    (zeta ℚ ^ m : IncidenceAlgebra ℚ P) =
      aeval (zeta ℚ - 1 : IncidenceAlgebra ℚ P) ((1 + X : ℚ[X]) ^ m) := by
  simp

/-- *Values of the zeta polynomial at the naturals*: `Z(a, b; m) = ζ^m(a, b)`. -/
theorem eval_natCast_zetaPoly (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  rw [eval_zetaPoly, zeta_pow_eq_aeval, aeval_zeta_sub_one_apply _ le_rfl]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_one_add_X_pow, Ring.choose_natCast]

omit [DecidableLE P] in
/-- The value of the zeta polynomial at a natural number `m` is the number of `m`-step
multichains from `a` to `b`. -/
theorem eval_natCast_zetaPoly_eq_numMultichains (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (m : ℚ) = numMultichains m a b := by
  classical
  rw [eval_natCast_zetaPoly, zeta_pow_apply]

omit [DecidableLE P] in
/-- The iterated forward differences of the zeta polynomial at `0` count chains:
`(Δ^k Z(a, b; ·))(0) = c_k(a, b)`. -/
theorem fwdDiff_iter_eval_zetaPoly (k : ℕ) (a b : P) :
    (fwdDiff 1)^[k] (zetaPoly a b).eval 0 = numChains k a b := by
  classical
  -- The `k`-th difference of `m ↦ ζ^m` at `0` is `(ζ - 1)^k`.
  have h := congr($(fwdDiff_addChar_eq (AddChar.toMonoidHomEquiv.symm
    (powersHom _ (zeta ℚ : IncidenceAlgebra ℚ P))) 0 1 k) a b)
  simpa [-zsmul_eq_mul, fwdDiff_iter_eq_sum_shift, _root_.sum_apply, eval_natCast_zetaPoly,
    zeta_sub_one_pow_apply] using h

omit [DecidableLE P] in
/-- If the zeta polynomial of the pair `a, b` is `X ^ n`, then the number of chains of length `k`
from `a` to `b` is `k! S(n, k)`, where `S(n, k)` is the Stirling number of the second kind. -/
theorem numChains_eq_factorial_mul_stirlingSecond_of_zetaPoly_eq_X_pow {a b : P} {n : ℕ}
    (h : zetaPoly a b = X ^ n) (k : ℕ) :
    numChains k a b = k.factorial * Nat.stirlingSecond n k := by
  have hk := fwdDiff_iter_eval_zetaPoly k a b
  simp_rw [h, eval_pow, eval_X, fwdDiff_iter_pow_apply_zero] at hk
  exact_mod_cast hk.symm

omit [DecidableLE P] in
/-- *The zeta polynomial at `x + 1`*: `Z(a, b; x + 1) = ∑_{a ≤ t ≤ b} Z(a, t; x)`. At a natural
number `m` this sorts the `(m + 1)`-step multichains from `a` to `b` by their entry `t` before
the last one. -/
theorem zetaPoly_comp_X_add_one (a b : P) :
    (zetaPoly a b).comp (X + 1) = ∑ t ∈ Icc a b, zetaPoly a t := by
  classical
  refine eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_comp, eval_add, eval_X, eval_one, eval_finsetSum]
  rw [← Nat.cast_succ, eval_natCast_zetaPoly, pow_succ, IncidenceAlgebra.mul_apply]
  refine sum_congr rfl fun t ht => ?_
  rw [zeta_of_le (mem_Icc.1 ht).2, mul_one, eval_natCast_zetaPoly]

omit [DecidableLE P] in
/-- *Values of the zeta polynomial at the negative integers*: `Z(a, b; -m) = μ^m(a, b)`. For
`m = 1` this is Philip Hall's theorem `μ(a, b) = c_0(a, b) - c_1(a, b) + c_2(a, b) - ⋯`. -/
theorem eval_neg_natCast_zetaPoly (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  classical
  set η : IncidenceAlgebra ℚ P := zeta ℚ - 1
  set N := #(Icc a b)
  -- `q = ∑_{k < N} (-m choose k) X^k` truncates the binomial series of `(1 + X)^(-m)`, so that
  -- `Z(a, b; -m) = q(η)(a, b)`.
  set q : ℚ[X] := PowerSeries.trunc N (PowerSeries.binomialSeries ℚ (-(m : ℚ)))
  have hq {j : ℕ} (hj : j < N) : q.coeff j = Ring.choose (-(m : ℚ)) j := by
    simp [q, PowerSeries.coeff_trunc, hj]
  -- `(1 + X)^m (1 + X)^(-m) = 1` as binomial series (Chu–Vandermonde).
  have hser : ((1 + PowerSeries.X) ^ m * PowerSeries.binomialSeries ℚ (-(m : ℚ)) :
      PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.binomialSeries_nat (R := ℚ), ← PowerSeries.binomialSeries_add,
      add_neg_cancel, PowerSeries.binomialSeries_zero]
  -- Below `N`, truncating the second factor does not change the coefficients of `hser`.
  have hcoeff {k : ℕ} (hk : k < N) : ((1 + X) ^ m * q).coeff k = if k = 0 then 1 else 0 := by
    have h := congrArg (fun f => PowerSeries.coeff k (PowerSeries.trunc N f : PowerSeries ℚ)) hser
    rw [← PowerSeries.trunc_mul_trunc] at h
    simp only [PowerSeries.coeff_coe_trunc_of_lt hk, PowerSeries.coeff_one] at h
    rw [← coeff_coe]
    push_cast
    exact h
  -- Hence `ζ^m q(η)` agrees with `1` on every interval inside `[a, b]`.
  have key {x : P} (hx : x ∈ Icc a b) : (zeta ℚ ^ m * aeval η q : IncidenceAlgebra ℚ P) x b =
      (1 : IncidenceAlgebra ℚ P) x b := by
    obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
    rw [zeta_pow_eq_aeval, ← map_mul,
      aeval_zeta_sub_one_apply _ (card_le_card (Icc_subset_Icc_left hax)),
      sum_congr rfl fun k hk => by rw [hcoeff (mem_range.1 hk)]]
    -- Only the `k = 0` term `c_0(x, b)` survives.
    simp [hax.trans hxb, IncidenceAlgebra.one_apply]
  calc (zetaPoly a b).eval (-(m : ℚ)) = (aeval η q) a b := by
        rw [eval_zetaPoly, aeval_zeta_sub_one_apply q le_rfl]
        exact sum_congr rfl fun k hk => by rw [hq (mem_range.1 hk)]
    _ = (mu ℚ ^ m * (zeta ℚ ^ m * aeval η q) : IncidenceAlgebra ℚ P) a b := by
        rw [← mul_assoc, pow_mul_pow_eq_one m (mu_mul_zeta ℚ P), one_mul]
    _ = (mu ℚ ^ m * 1 : IncidenceAlgebra ℚ P) a b := by
        rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun x hx => by rw [key hx]
    _ = _ := by rw [mul_one]

/-- *Values of the zeta polynomial at the integers*: `Z(a, b; n) = ζ^n(a, b)` for every integer
`n`. Here `u` is the zeta function as a unit of the incidence algebra; its inverse is the Möbius
function. -/
theorem eval_intCast_zetaPoly {u : (IncidenceAlgebra ℚ P)ˣ}
    (hu : (u : IncidenceAlgebra ℚ P) = zeta ℚ) (n : ℤ) (a b : P) :
    (zetaPoly a b).eval (n : ℚ) = (u ^ n).val a b := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, eval_natCast_zetaPoly, zpow_natCast, Units.val_pow_eq_pow_val, hu]
  · have hinv : u⁻¹.val = mu ℚ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hu, zeta_mul_mu])
    rw [Int.cast_neg, Int.cast_natCast, eval_neg_natCast_zetaPoly, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, hinv]

end TauCeti
