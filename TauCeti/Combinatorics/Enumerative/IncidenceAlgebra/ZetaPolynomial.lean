/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import Mathlib.Algebra.Polynomial.Coeff
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Order.Fin.Tuple
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Chain counts and the zeta polynomial of a pair of elements

Let `a, b` be elements of a locally finite partial order. A *chain of length `k`* from `a` to
`b` is a chain `a = t₀ < t₁ < ⋯ < t_k = b`, counted as its set of elements, and
`TauCeti.numChains k a b` is the number `c_k(a, b)` of them. An *`m`-step multichain* from `a`
to `b` is a monotone map `t : Fin (m + 1) → P` with `t 0 = a` and `t m = b`, and
`TauCeti.numMultichains m a b` is their number.

The **zeta polynomial** of the pair `a, b` is
`Z(a, b; x) = ∑_{k < #[a, b]} c_k(a, b) (x choose k) ∈ ℚ[x]`, where `(x choose k)` is the binomial
polynomial `Ring.choose X k`. For `a = ⊥` and `b = ⊤` in a bounded finite poset this is
Stanley's zeta polynomial `Z(P, x)`. Its values at the integers are the entries of the powers of
the zeta and Möbius functions in the incidence algebra: for every natural `m`,

* `Z(a, b; m) = ζ^m(a, b)`, the number of `m`-step multichains from `a` to `b`
  (`TauCeti.eval_natCast_zetaPoly`, `IncidenceAlgebra.pow_zeta_apply`);
* `Z(a, b; -m) = μ^m(a, b)` (`TauCeti.eval_neg_natCast_zetaPoly`).

For `m = 1` the second identity is Philip Hall's theorem `μ(a, b) = c_0 - c_1 + c_2 - ⋯`.

The proof writes `ζ = 1 + η` with `η = ζ - 1`. Removing the top element of a chain shows that
`η^k(a, b) = c_k(a, b)` (`IncidenceAlgebra.pow_zeta_sub_one_apply`), which vanishes once
`k ≥ #[a, b]`. Hence evaluating a polynomial in `η` at `(a, b)` only sees its coefficients
below `#[a, b]` (`IncidenceAlgebra.aeval_zeta_sub_one_apply`). The binomial theorem gives
`ζ^m = (1 + η)^m`, and the Chu–Vandermonde identity shows that `(1 + η)^m` times
`∑_k (-m choose k) η^k` is the identity on every interval, so this sum agrees with `μ^m` there.

## Main definitions

* `TauCeti.numChains k a b`: the number of chains of length `k` from `a` to `b`.
* `TauCeti.numMultichains m a b`: the number of `m`-step multichains from `a` to `b`.
* `TauCeti.zetaPoly a b`: the zeta polynomial of the pair `a, b`.

## Main results

* `IncidenceAlgebra.pow_zeta_sub_one_apply`: `(ζ - 1)^k(a, b) = c_k(a, b)`.
* `IncidenceAlgebra.pow_zeta_apply`: `ζ^m(a, b)` is the number of `m`-step multichains.
* `TauCeti.eval_natCast_zetaPoly`: `Z(a, b; m) = ζ^m(a, b)`, and
  `TauCeti.eval_natCast_zetaPoly_eq_numMultichains`: `Z(a, b; m)` counts `m`-step multichains.
* `TauCeti.eval_neg_natCast_zetaPoly`: `Z(a, b; -m) = μ^m(a, b)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.8.5 and
  §3.12, Proposition 3.12.1.
-/

public section

open Finset Polynomial IncidenceAlgebra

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
theorem numChains_eq_zero_of_not_le {k : ℕ} {a b : P} (hab : ¬a ≤ b) : numChains k a b = 0 :=
  numChains_eq_zero_of_card_le (by simp [Icc_eq_empty hab])

/-- A sum of multiples of the chain counts `c_k(a, b)` may be cut off at any `N ≥ #[a, b]`. -/
private theorem sum_range_mul_numChains {R : Type*} [Semiring R] (f : ℕ → R) {a b : P} {N : ℕ}
    (hN : #(Icc a b) ≤ N) :
    ∑ k ∈ range N, f k * numChains k a b = ∑ k ∈ range #(Icc a b), f k * numChains k a b :=
  (sum_subset (range_mono hN) fun k _ hk => by
    rw [numChains_eq_zero_of_card_le (by simpa using hk), Nat.cast_zero, mul_zero]).symm

end NumChains

section NumMultichains

variable {P : Type*} [PartialOrder P]

/-- The number of `m`-step multichains `a = t₀ ≤ t₁ ≤ ⋯ ≤ t_m = b` from `a` to `b`. -/
noncomputable def numMultichains (m : ℕ) (a b : P) : ℕ :=
  Nat.card {t : Fin (m + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b}

/-- `numMultichains m a b` counts the monotone maps `Fin (m + 1) → P` from `a` to `b`. -/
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
    exact Or.inl ⟨fun t => hab (t.property.2.1.symm.trans t.property.2.2)⟩

/-- The `(m + 1)`-step multichains from `a` to `b` whose entry after `a` is `x` are the `m`-step
multichains from `x` to `b` with `a` prepended. -/
private def multichainsSuccFiberEquiv [LocallyFiniteOrder P] (m : ℕ) (a b : P) (x : Icc a b) :
    {t : {t : Fin (m + 2) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last (m + 1)) = b} //
      t.val 1 = x} ≃ {t : Fin (m + 1) → P // Monotone t ∧ t 0 = x ∧ t (Fin.last m) = b} where
  toFun t := ⟨Fin.tail t.val.val, t.val.property.1.comp Fin.strictMono_succ.monotone,
    by simpa [Fin.tail] using t.property, t.val.property.2.2⟩
  invFun t := ⟨⟨Fin.cons a t.val, monotone_vecCons.2
    ⟨(mem_Icc.1 x.property).1.trans_eq t.property.2.1.symm, t.property.1⟩, rfl,
      t.property.2.2⟩, by simpa using t.property.2.1⟩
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

/-- The value of the zeta polynomial at `r` is `∑_k c_k(a, b) (r choose k)`. -/
theorem eval_zetaPoly (r : ℚ) (a b : P) :
    (zetaPoly a b).eval r = ∑ k ∈ range #(Icc a b), Ring.choose r k * numChains k a b := by
  rw [zetaPoly, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_natCast, ← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, eval_X,
    mul_comm]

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

variable {R P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- The powers of `η = ζ - 1` count chains: `(ζ - 1)^k(a, b)` is the number of chains of length
`k` from `a` to `b`. -/
theorem pow_zeta_sub_one_apply [Ring R] (k : ℕ) (a b : P) :
    ((zeta R - 1 : IncidenceAlgebra R P) ^ k) a b = numChains k a b := by
  induction k generalizing b with
  | zero => rw [pow_zero, one_apply, numChains_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, mul_apply, numChains_succ, Nat.cast_sum]
    by_cases hab : a ≤ b
    · rw [Icc_eq_cons_Ico hab, sum_cons]
      have hbb : (zeta R - 1 : IncidenceAlgebra R P) b b = 0 := by simp [sub_apply]
      rw [hbb, mul_zero, zero_add]
      refine sum_congr rfl fun x hx => ?_
      have hxb := (mem_Ico.1 hx).2
      rw [sub_apply, zeta_of_le hxb.le, one_apply, ite_eq_right hxb.ne, sub_zero, mul_one, ih]
    · simp [Icc_eq_empty hab, Ico_eq_empty (mt le_of_lt hab)]

/-- Evaluating a polynomial `p` in `η = ζ - 1` at `(a, b)` only sees the coefficients of `p` of
degree below `N` for any `N ≥ #[a, b]`: `p(η)(a, b) = ∑_{k < N} p_k c_k(a, b)`. -/
theorem aeval_zeta_sub_one_apply [CommRing R] (p : R[X]) {a b : P} {N : ℕ}
    (hN : #(Icc a b) ≤ N) :
    (aeval (zeta R - 1 : IncidenceAlgebra R P) p) a b =
      ∑ k ∈ range N, p.coeff k * numChains k a b := by
  rw [aeval_eq_sum_range, sum_apply]
  simp only [coe_constSMul, Pi.smul_apply, Finset.sum_apply, pow_zeta_sub_one_apply,
    smul_eq_mul]
  rw [sum_range_mul_numChains _ hN, ← sum_range_mul_numChains (fun k => p.coeff k)
    (le_max_right (p.natDegree + 1) #(Icc a b))]
  exact sum_subset (range_mono (le_max_left _ _)) fun k _ hk => by
    rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk), zero_mul]

/-- The powers of the zeta function count multichains: `ζ^m(a, b)` is the number of `m`-step
multichains `a = t₀ ≤ t₁ ≤ ⋯ ≤ t_m = b`. -/
theorem pow_zeta_apply [Semiring R] (m : ℕ) (a b : P) :
    (zeta R ^ m : IncidenceAlgebra R P) a b = numMultichains m a b := by
  induction m generalizing a with
  | zero => rw [pow_zero, one_apply, numMultichains_zero]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', mul_apply, numMultichains_succ, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [zeta_of_le (mem_Icc.1 hx).1, one_mul, ih]

end IncidenceAlgebra

namespace TauCeti

open IncidenceAlgebra

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

/-- `ζ^m = (1 + η)^m` with `η = ζ - 1`. -/
private theorem pow_zeta_eq_aeval (m : ℕ) :
    (zeta ℚ ^ m : IncidenceAlgebra ℚ P) =
      aeval (zeta ℚ - 1 : IncidenceAlgebra ℚ P) ((1 + X : ℚ[X]) ^ m) := by
  simp

/-- *Values of the zeta polynomial at the naturals*: `Z(a, b; m) = ζ^m(a, b)`. -/
theorem eval_natCast_zetaPoly (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  rw [eval_zetaPoly, pow_zeta_eq_aeval, aeval_zeta_sub_one_apply _ le_rfl]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_one_add_X_pow, Ring.choose_natCast]

omit [DecidableLE P] in
/-- The value of the zeta polynomial at a natural number `m` is the number of `m`-step
multichains from `a` to `b`. -/
theorem eval_natCast_zetaPoly_eq_numMultichains (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (m : ℚ) = numMultichains m a b := by
  classical
  rw [eval_natCast_zetaPoly, pow_zeta_apply]

omit [DecidableLE P] in
/-- *Values of the zeta polynomial at the negative integers*: `Z(a, b; -m) = μ^m(a, b)`. For
`m = 1` this is Philip Hall's theorem `μ(a, b) = c_0(a, b) - c_1(a, b) + c_2(a, b) - ⋯`. -/
theorem eval_neg_natCast_zetaPoly (m : ℕ) (a b : P) :
    (zetaPoly a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  classical
  set η : IncidenceAlgebra ℚ P := zeta ℚ - 1
  set N := #(Icc a b)
  -- `q = ∑_{k < N} (-m choose k) X^k`, so that `Z(a, b; -m) = q(η)(a, b)`.
  set q : ℚ[X] := ∑ k ∈ range N, C (Ring.choose (-(m : ℚ)) k) * X ^ k
  have hq {j : ℕ} (hj : j < N) : q.coeff j = Ring.choose (-(m : ℚ)) j := by
    simp [q, hj]
  -- By Chu–Vandermonde, `ζ^m q(η)` agrees with `1` on every interval inside `[a, b]`.
  have key {x : P} (hx : x ∈ Icc a b) : (zeta ℚ ^ m * aeval η q : IncidenceAlgebra ℚ P) x b =
      (1 : IncidenceAlgebra ℚ P) x b := by
    obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
    rw [pow_zeta_eq_aeval, ← map_mul,
      aeval_zeta_sub_one_apply _ (card_le_card (Icc_subset_Icc_left hax))]
    have hcoeff : ∀ k ∈ range N, ((1 + X) ^ m * q).coeff k * numChains k x b =
        if k = 0 then (numChains k x b : ℚ) else 0 := by
      intro k hk
      rw [coeff_mul]
      have : ∑ ij ∈ antidiagonal k, ((1 + X) ^ m : ℚ[X]).coeff ij.1 * q.coeff ij.2 =
          ∑ ij ∈ antidiagonal k, Ring.choose (m : ℚ) ij.1 * Ring.choose (-(m : ℚ)) ij.2 := by
        refine sum_congr rfl fun ij hij => ?_
        rw [coeff_one_add_X_pow, Ring.choose_natCast,
          hq (by have := mem_antidiagonal.1 hij; have := mem_range.1 hk; omega)]
      rw [this, ← Ring.add_choose_eq _ (Commute.all _ _), add_neg_cancel, Ring.choose_zero_ite]
      split_ifs <;> simp
    rw [sum_congr rfl hcoeff, sum_ite_eq' (range N) 0, ite_eq_left (mem_range.2 (card_pos.2
      ⟨a, left_mem_Icc.2 (hax.trans hxb)⟩)), numChains_zero, IncidenceAlgebra.one_apply]
    split_ifs <;> simp
  have hμζ : (mu ℚ ^ m * zeta ℚ ^ m : IncidenceAlgebra ℚ P) = 1 := by
    have hc : Commute (mu ℚ : IncidenceAlgebra ℚ P) (zeta ℚ) :=
      (mu_mul_zeta ℚ P).trans zeta_mul_mu.symm
    rw [← hc.mul_pow, mu_mul_zeta, one_pow]
  calc (zetaPoly a b).eval (-(m : ℚ)) = (aeval η q) a b := by
        rw [eval_zetaPoly, aeval_zeta_sub_one_apply q le_rfl]
        exact sum_congr rfl fun k hk => by rw [hq (mem_range.1 hk)]
    _ = (mu ℚ ^ m * (zeta ℚ ^ m * aeval η q) : IncidenceAlgebra ℚ P) a b := by
        rw [← mul_assoc, hμζ, one_mul]
    _ = (mu ℚ ^ m * 1 : IncidenceAlgebra ℚ P) a b := by
        rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
        exact sum_congr rfl fun x hx => by rw [key hx]
    _ = _ := by rw [mul_one]

end TauCeti
