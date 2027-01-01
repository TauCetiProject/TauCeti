/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Algebra.Ring.NegOnePow

/-!
# A nonrecursive chain formula for Kazhdan–Lusztig polynomials

For a strict Bruhat chain `C = (u = a₀ < a₁ < ⋯ < a_k = v)` with `k ≥ 1` steps, the truncated
R-polynomial `R_C` (`CoxeterSystem.rChainPolynomial v`) is `R(a₀, a₁)` when `k = 1`, and
`R(a₀, a₁) · L_{<d(a₁, v)/2}(R_{(a₁, …, a_k)})` when `k ≥ 2`. Here `d(a, v) = ℓ(v) - ℓ(a)`, and
`L_{<d/2}` keeps the coefficients of `q ^ i` with `2 i < d`, realized as the remainder modulo
`X ^ ((d + 1) / 2)`. The whole tail polynomial is truncated before the multiplication.

The main result `CoxeterSystem.pPolynomial_sub_reflect_eq_sum_strictChains` expresses the
difference between a Kazhdan–Lusztig polynomial and its bounded reciprocal as a signed sum over
strict chains:
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_C (-1) ^ k R_C`, with `d = ℓ(v) - ℓ(u)` and `k` the number of
steps of `C`. Truncating below `d / 2` gives the nonrecursive formula
`CoxeterSystem.pPolynomial_eq_sum_strictChains_modByMonic`, which expresses `P(u, v)` for
`u ≠ v` through R-polynomials alone. Both formulas hold in arbitrary, possibly infinite,
Coxeter groups, since the strict chains of a Bruhat interval form a finite set.

For distinct simple reflections `s` and `t`, the interval `[e, s t]` has the one-step chain
`e < s t` and the two-step chains `e < s < s t` and `e < t < s t`
(`CoxeterSystem.strictChains_one_simple_mul_simple_two`). They contribute `-(q - 1) ^ 2` and
twice `-(q - 1)`, so the chain sum is `1 - q ^ 2`
(`CoxeterSystem.sum_strictChains_rChainPolynomial_one_simple_mul_simple`).

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
equations (5.28)–(5.29), Theorem 5.5.2 and Corollary 5.5.3.
-/

public section

open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The truncated R-polynomial `R_C` of a chain `C = [a₀, a₁, …, a_k]` ending at `v`. It is
`R(a₀, a₁)` for a chain with one step, and `R(a₀, a₁)` times the truncation of the value on the
tail `[a₁, …, a_k]` below half of `ℓ(v) - ℓ(a₁)` for a chain with at least two steps. The upper
endpoint `v` is a parameter, intended to be the last entry of the chain; lists with no step have
value zero, and do not occur in the chain formulas. -/
noncomputable def rChainPolynomial (v : W) : List W → ℤ[X]
  | [a, b] => cs.rPolynomial a b
  | a :: b :: c :: l => cs.rPolynomial a b *
      (rChainPolynomial v (b :: c :: l) %ₘ X ^ ((cs.length v - cs.length b + 1) / 2))
  | _ => 0

/-- The truncated R-polynomial of the empty list is zero. -/
@[simp]
theorem rChainPolynomial_nil (v : W) : cs.rChainPolynomial v [] = 0 := by
  rw [rChainPolynomial] <;> simp

/-- The truncated R-polynomial of a chain with no step is zero. -/
@[simp]
theorem rChainPolynomial_singleton (v a : W) : cs.rChainPolynomial v [a] = 0 := by
  rw [rChainPolynomial] <;> simp

/-- A chain with one step has the R-polynomial of that step. -/
@[simp]
theorem rChainPolynomial_pair (v a b : W) : cs.rChainPolynomial v [a, b] = cs.rPolynomial a b := by
  rw [rChainPolynomial]

/-- A chain with at least two steps multiplies its first R-polynomial by the truncation of the
value on its tail. -/
@[simp]
theorem rChainPolynomial_cons_cons_cons (v a b c : W) (l : List W) :
    cs.rChainPolynomial v (a :: b :: c :: l) = cs.rPolynomial a b *
      (cs.rChainPolynomial v (b :: c :: l) %ₘ X ^ ((cs.length v - cs.length b + 1) / 2)) := by
  rw [rChainPolynomial]

variable {cs} in
/-- A chain `u < x < v` of two steps whose lengths each go up by one has truncated R-polynomial
`1 - q`: both steps have R-polynomial `q - 1`, and the truncation of the second below half of
`ℓ(v) - ℓ(x) = 1` is its constant coefficient `-1`. -/
theorem rChainPolynomial_eq_one_sub_X_of_length_sub_eq_one {u x v : W} (hux : cs.BruhatLE u x)
    (hxv : cs.BruhatLE x v) (hux' : cs.length x - cs.length u = 1)
    (hxv' : cs.length v - cs.length x = 1) :
    cs.rChainPolynomial v [u, x, v] = 1 - X := by
  rw [rChainPolynomial_cons_cons_cons, rChainPolynomial_pair,
    cs.rConditions_rPolynomial.eq_X_sub_one hux hux',
    cs.rConditions_rPolynomial.eq_X_sub_one hxv hxv', hxv']
  norm_num [modByMonic_X]

variable [DecidableEq W]

/-- Prepending a first step `a` to a strict Bruhat chain with at least one step from `c`
multiplies `R(a, c)` by the truncation of the value on that chain. -/
theorem rChainPolynomial_cons_of_mem_strictChains (v a : W) {c b : W} {m : ℕ} {l : List W}
    (hl : letI := cs.bruhatPartialOrder
      letI := cs.bruhatLocallyFiniteOrder
      l ∈ TauCeti.strictChains c b (m + 1)) :
    cs.rChainPolynomial v (a :: l) = cs.rPolynomial a c *
      (cs.rChainPolynomial v l %ₘ X ^ ((cs.length v - cs.length c + 1) / 2)) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  obtain ⟨x, -, l', hl', rfl⟩ := TauCeti.mem_strictChains_succ.1 hl
  have h := TauCeti.head?_eq_of_mem_strictChains hl'
  match l', h with
  | y :: t, _ => rw [rChainPolynomial_cons_cons_cons]

/-- Prepending a first step `u` to the strict Bruhat chains from `c` with at least one and at
most `n` steps turns their signed sum into minus `R(u, c)` times its truncation. -/
private theorem sum_range_strictChains_cons (u : W) {c v : W} (n : ℕ) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
        (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v (u :: l) =
      -(cs.rPolynomial u c * ((∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
        (-1) ^ (m + 1) * cs.rChainPolynomial v l) %ₘ
          X ^ ((cs.length v - cs.length c + 1) / 2))) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  conv_rhs =>
    simp only [← modByMonicHom_apply, map_sum,
      TauCeti.neg_one_pow_mul_eq_neg_one_pow_smul ℤ, map_smul]
  simp only [← TauCeti.neg_one_pow_mul_eq_neg_one_pow_smul ℤ, modByMonicHom_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [cs.rChainPolynomial_cons_of_mem_strictChains v u hl, pow_succ]
  ring

/-- **Chain formula for the reciprocal difference.** The difference between a Kazhdan–Lusztig
polynomial and its bounded reciprocal is the sum, over the strict Bruhat chains
`u = a₀ < ⋯ < a_k = v` with `k ≥ 1` steps, of `(-1) ^ k R_C`:
`P(u, v) - q ^ d P(u, v)(1/q) = ∑_C (-1) ^ k R_C`, where `d = ℓ(v) - ℓ(u)`. A strict chain has
at most `d` steps, so the range of `k` loses no chain. -/
theorem pPolynomial_sub_reflect_eq_sum_strictChains (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pPolynomial u v - reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ m ∈ Finset.range (cs.length v - cs.length u),
        ∑ l ∈ TauCeti.strictChains u v (m + 1), (-1) ^ (m + 1) * cs.rChainPolynomial v l := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases huv : cs.BruhatLE u v
    swap
    · rw [cs.pPolynomial_eq_zero_of_not_bruhatLE huv, reflect_zero, sub_zero,
        TauCeti.sum_range_strictChains_succ_eq_zero (by
          intro h
          exact huv (by simpa only [cs.bruhatPartialOrder_le] using h.le))]
    obtain rfl | hne := eq_or_ne u v
    · subst hd
      simp
    have huv' : u < v := cs.bruhatPartialOrder_lt.2 ⟨huv, hne⟩
    have hvmem : v ∈ Finset.Ioc u v := Finset.mem_Ioc.2 ⟨huv', le_rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := huv.length_lt_of_ne hne; omega⟩
    -- The left side is minus the triangular sum over the half-open interval `(u, v]`.
    have hleft : cs.pPolynomial u v - reflect (n + 1) (cs.pPolynomial u v) =
        -∑ c ∈ Finset.Ioc u v, cs.rPolynomial u c * cs.pPolynomial c v := by
      rw [← hd, ← neg_sub, cs.pConditions_pPolynomial.reflect_sub_self_eq_sum huv,
        ← cs.bruhatLocallyFiniteOrder_Icc, Finset.Icc_erase_left]
    -- Each chain with at least two steps is a first step `u < c` followed by a chain from `c`.
    have hterm : ∀ c ∈ Finset.Ioc u v,
        ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains c v (m + 1),
            (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v (u :: l) =
          if c = v then 0 else -(cs.rPolynomial u c * cs.pPolynomial c v) := by
      intro c hc
      rw [← Finset.Icc_erase_left, cs.bruhatLocallyFiniteOrder_Icc] at hc
      obtain ⟨-, hcv'', hlt⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase hc
      rw [cs.sum_range_strictChains_cons u n]
      split_ifs with hcv'
      · subst hcv'
        simp
      · rw [TauCeti.sum_range_strictChains_succ_eq cs.bruhatPartialOrder_length_strictMono
            (by omega), ← ih (cs.length v - cs.length c) (by omega) c rfl,
          sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt hcv'' hcv')]
    -- The chain with a single step contributes `-R(u, v)`.
    have h₀ : ∑ l ∈ TauCeti.strictChains u v (0 + 1), (-1) ^ (0 + 1) * cs.rChainPolynomial v l =
        -cs.rPolynomial u v := by
      simp [TauCeti.strictChains_one_of_lt huv']
    have h₁ : ∑ m ∈ Finset.range n, ∑ l ∈ TauCeti.strictChains u v (m + 1 + 1),
          (-1) ^ (m + 1 + 1) * cs.rChainPolynomial v l =
        ∑ c ∈ Finset.Ioc u v, if c = v then 0 else -(cs.rPolynomial u c * cs.pPolynomial c v) := by
      rw [Finset.sum_congr rfl fun m _ => TauCeti.sum_strictChains_succ _ u v (m + 1),
        Finset.sum_comm]
      exact Finset.sum_congr rfl hterm
    rw [hleft, Finset.sum_range_succ', h₀, h₁, Finset.sum_ite_eq_sum_erase,
      ← Finset.sum_erase_add _ _ hvmem, cs.pPolynomial_self, mul_one, Finset.sum_neg_distrib,
      neg_add, add_comm]

/-- **Nonrecursive chain formula for Kazhdan–Lusztig polynomials.** For `u ≠ v`, the
Kazhdan–Lusztig polynomial `P(u, v)` is the sum, over the strict Bruhat chains
`u = a₀ < ⋯ < a_k = v` with `k ≥ 1` steps, of `(-1) ^ k L_{<d/2}(R_C)`, where
`d = ℓ(v) - ℓ(u)` and `L_{<d/2}` keeps the coefficients of `q ^ i` with `2 i < d`. -/
theorem pPolynomial_eq_sum_strictChains_modByMonic {u v : W} (hne : u ≠ v) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pPolynomial u v =
      ∑ m ∈ Finset.range (cs.length v - cs.length u), ∑ l ∈ TauCeti.strictChains u v (m + 1),
        (-1) ^ (m + 1) *
          (cs.rChainPolynomial v l %ₘ X ^ ((cs.length v - cs.length u + 1) / 2)) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  by_cases huv : cs.BruhatLE u v
  · rw [← sub_reflect_modByMonic_X_pow_half (cs.two_mul_natDegree_pPolynomial_lt huv hne),
      cs.pPolynomial_sub_reflect_eq_sum_strictChains]
    simp only [← modByMonicHom_apply, map_sum,
      TauCeti.neg_one_pow_mul_eq_neg_one_pow_smul ℤ, map_smul]
  · rw [cs.pPolynomial_eq_zero_of_not_bruhatLE huv,
      TauCeti.sum_range_strictChains_succ_eq_zero (by
        intro h
        exact huv (by simpa only [cs.bruhatPartialOrder_le] using h.le))]

/-! ### The chain formula below a product of two simple reflections -/

/-- For distinct simple reflections `s` and `t`, the strict Bruhat chains with two steps from the
identity to `s t` are `e < s < s t` and `e < t < s t`. -/
theorem strictChains_one_simple_mul_simple_two {i j : B} (hij : i ≠ j) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    TauCeti.strictChains 1 (cs.simple i * cs.simple j) 2 =
      {[1, cs.simple i, cs.simple i * cs.simple j],
        [1, cs.simple j, cs.simple i * cs.simple j]} := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have hred : cs.IsReduced [i, j] := cs.isReduced_pair_iff.2 hij
  have hlen : cs.length (cs.simple i * cs.simple j) = 2 := by
    simpa [wordProd_cons] using hred.eq
  have hiv : cs.simple i ≠ cs.simple i * cs.simple j := fun h => by simp [← h] at hlen
  have hjv : cs.simple j ≠ cs.simple i * cs.simple j := fun h => by simp [← h] at hlen
  -- By the subword criterion, the elements below `s t` are `e`, `s`, `t` and `s t`.
  have hle (c : W) : cs.BruhatLE c (cs.simple i * cs.simple j) ↔
      c = 1 ∨ c = cs.simple i ∨ c = cs.simple j ∨ c = cs.simple i * cs.simple j := by
    have hv : cs.simple i * cs.simple j = cs.wordProd [i, j] := by simp [wordProd_cons]
    rw [hv, cs.bruhatLE_wordProd_iff_mem hred]
    simp [List.sublists_cons, wordProd_cons]
  have hmid (c : W) : 1 < c ∧ c < cs.simple i * cs.simple j ↔
      c = cs.simple i ∨ c = cs.simple j := by
    rw [cs.bruhatPartialOrder_lt, cs.bruhatPartialOrder_lt, hle]
    constructor
    · rintro ⟨⟨-, h1⟩, rfl | rfl | rfl | rfl, hcv⟩
      exacts [absurd rfl h1, .inl rfl, .inr rfl, absurd rfl hcv]
    · rintro (rfl | rfl)
      · exact ⟨⟨cs.one_bruhatLE _, (cs.simple_ne_one i).symm⟩, .inr (.inl rfl), hiv⟩
      · exact ⟨⟨cs.one_bruhatLE _, (cs.simple_ne_one j).symm⟩, .inr (.inr (.inl rfl)), hjv⟩
  ext l
  rw [← one_add_one_eq_two, TauCeti.mem_strictChains_succ]
  simp only [Finset.mem_Ioc, TauCeti.mem_strictChains_one, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨c, ⟨h1, -⟩, l', ⟨hcv, rfl⟩, rfl⟩
    rcases (hmid c).1 ⟨h1, hcv⟩ with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · obtain ⟨h1, h2⟩ := (hmid _).2 (.inl rfl)
      exact ⟨_, ⟨h1, h2.le⟩, _, ⟨h2, rfl⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := (hmid _).2 (.inr rfl)
      exact ⟨_, ⟨h1, h2.le⟩, _, ⟨h2, rfl⟩, rfl⟩

/-- **The chain formula on `e < s t`.** For distinct simple reflections `s` and `t`, the chain
`e < s t` contributes `-(q - 1) ^ 2`, and each of the chains `e < s < s t` and `e < t < s t`
contributes `-(q - 1)`. So the signed sum of
`CoxeterSystem.pPolynomial_sub_reflect_eq_sum_strictChains` over the strict chains from `e` to
`s t` is `1 - q ^ 2`, which is `P(e, s t) - q ^ 2 P(e, s t)(1/q)` for `P(e, s t) = 1`. -/
theorem sum_strictChains_rChainPolynomial_one_simple_mul_simple {i j : B} (hij : i ≠ j) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ∑ m ∈ Finset.range 2, ∑ l ∈ TauCeti.strictChains 1 (cs.simple i * cs.simple j) (m + 1),
        (-1) ^ (m + 1) * cs.rChainPolynomial (cs.simple i * cs.simple j) l = 1 - X ^ 2 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have hlen : cs.length (cs.simple i * cs.simple j) = 2 := by
    simpa [wordProd_cons] using (cs.isReduced_pair_iff.2 hij).eq
  have hlt : 1 < cs.simple i * cs.simple j :=
    cs.bruhatPartialOrder_lt.2 ⟨cs.one_bruhatLE _, fun h => by simp [← h] at hlen⟩
  have hi : cs.BruhatLE (cs.simple i) (cs.simple i * cs.simple j) :=
    (cs.bruhatStep_mul_simple j (by simp [hlen])).bruhatLE
  have hj : cs.BruhatLE (cs.simple j) (cs.simple i * cs.simple j) :=
    (cs.bruhatStep_simple_mul i (by simp [hlen])).bruhatLE
  have hne : [1, cs.simple i, cs.simple i * cs.simple j] ≠
      [1, cs.simple j, cs.simple i * cs.simple j] := by
    simpa using cs.simple_injective.ne hij
  rw [Finset.sum_range_succ, Finset.sum_range_one, TauCeti.strictChains_one_of_lt hlt,
    one_add_one_eq_two, cs.strictChains_one_simple_mul_simple_two hij, Finset.sum_singleton,
    Finset.sum_pair hne,
    rChainPolynomial_pair, rPolynomial_one_simple_mul_simple hij,
    rChainPolynomial_eq_one_sub_X_of_length_sub_eq_one (cs.one_bruhatLE _) hi (by simp)
      (by simp [hlen]),
    rChainPolynomial_eq_one_sub_X_of_length_sub_eq_one (cs.one_bruhatLE _) hj (by simp)
      (by simp [hlen])]
  ring

end CoxeterSystem
